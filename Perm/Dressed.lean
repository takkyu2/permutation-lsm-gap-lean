module

public import Perm.GraphProject

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM

variable {I V A : Type} [Fintype I] [DecidableEq I] [Fintype V] [Fintype A]
variable (G : Net V A) (R : Relabel I V) (L : ℕ) (x : I → V → ℝ) (d : I → A → ℝ)

structure ParticleTwist : Prop where
  size : 0 < L
  label : ∀ (s : Sym I) i z, x (s i) (R s z) = x i z
  invariant : ∀ (s : Sym I) i, carries G (d i) (d (s i)) (R s)
  lift : ∀ i, lifted G (d i) L (x i)

def weight (f : I → V → ℝ) := 1 - mass G (mean (waves L x f))

variable {G R L x d}
omit [Fintype I] [DecidableEq I] in
theorem wave_cov (h : ParticleTwist G R L x d) {f : I → V → ℝ}
    (hc : ∀ (s : Sym I) i v, f (s i) (R s v) = f i v) :
    ensemble R (waves L x f) := by
  intro s i
  funext v
  simp only [waves,wave,Function.comp_apply,h.label,hc]

omit [Fintype I] [DecidableEq I] in
theorem graph_netSym (h : ParticleTwist G R L x d) (i : I) : netSym G R := by
  intro s
  obtain ⟨hm,u,hw⟩ := h.invariant s i
  refine ⟨hm,u,?_⟩
  intro e
  obtain ⟨a,b|b⟩ := hw e
  · exact ⟨a,Or.inl ⟨b.1,b.2.1,rfl⟩⟩
  · exact ⟨a,Or.inr ⟨b.1,b.2.1,by simp⟩⟩

omit [DecidableEq I] in
theorem common_phase_weight (G : Net V A) (f : I → V → ℝ) (b : V → ℝ) :
    weight G L x (fun i => f i - b) = weight G L x f := by
  have hh (v : V) : mean (waves L x (fun i => f i - b)) v =
      cis (-(k L * b v)) * mean (waves L x f) v := by
    have he (i : I) : waves L x (fun i => f i - b) i v =
        cis (-(k L * b v)) * waves L x f i v := by
      simp only [waves,wave,Pi.sub_apply,← cis_add]
      congr 1
      ring
    simp only [mean,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,he,← Finset.mul_sum]
    ring
  simp only [weight,mass,hh,norm_mul,cis_norm,one_mul]

theorem weight_lower (h : netSym G R) {f : I → V → ℝ}
    (hz : ensemble R (waves L x 0)) (hy : ensemble R (waves L x f)) (i : I) :
    max 0 (Real.sqrt (weight G L x 0) - |k L| * Real.sqrt (metric G (f i))) ≤
    Real.sqrt (weight G L x f) := by
  have ht := active_distance h hz hy i
  rw [active_mass h hz i,active_mass h hy i] at ht
  have h1 := Real.sqrt_le_sqrt (phase_distance_mass G (k L) (x i) (f i))
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs] at h1
  simp only [waves, wave_mass, Pi.zero_apply] at ht
  refine max_le (Real.sqrt_nonneg _) (sub_le_iff_le_add.mpr ?_)
  exact ht.trans (add_le_add le_rfl h1)

theorem dressed_bound (h : ParticleTwist G R L x d) :
    ∃ f : I → V → ℝ, (∀ (s : Sym I) i v, f (s i) (R s v) = f i v) ∧
    ∀ i, anchored G (f i) ∧ curvature G (d i) = 2 * cost G (d i) (f i) ∧
      (∃ z : ℝ → V → ℂ, z 0 = 1 ∧ HasDerivAt z (imaginary (f i)) 0 ∧
        mass G (deriv z 0) = metric G (f i) ∧
        ∀ᶠ a in 𝓝 0, mass G (z a) = 1 ∧ form G (d i) a (z a) = band G (d i) a) ∧
      Gtag R i (active (waves L x f) i) ∧
      mass G (active (waves L x f) i) = weight G L x f ∧
      weight G L x f * stGap G R i ≤ k L ^ 2 * curvature G (d i) / 2 ∧
      max 0 (Real.sqrt (weight G L x 0) - |k L| * Real.sqrt (metric G (f i))) ≤
        Real.sqrt (weight G L x f) ∧
      max 0 (Real.sqrt (weight G L x 0) - |k L| * Real.sqrt (metric G (centered f i))) ≤
        Real.sqrt (weight G L x f) := by
  choose f z ha hc _ he hd hm hg using fun i => metric_exact G (d i)
  have hv : ∀ (s : Sym I) i v, f (s i) (R s v) = f i v := fun s i =>
    (corrector_move (h.invariant s i) (ha i) (ha (s i)) (hc i) (hc (s i))).1
  have hw := wave_cov h hv
  have hb : ensemble R (waves L x 0) := wave_cov h (fun _ _ _ => rfl)
  refine ⟨f,hv,?_⟩
  intro i
  have hr := graph_netSym h i
  have hp : mass G (active (waves L x f) i) = weight G L x f := by
    rw [active_mass hr hw i,weight]
    simp only [waves,wave_mass]
  refine ⟨ha i,hc i,⟨z i,he i,hd i,hm i,hg i⟩,active_st hw i,hp,?_,weight_lower hr hb hw i,?_⟩
  · rw [← hp,hc i]
    refine ((graph_st_trial hr hw i).trans (wave_energy h.size (h.lift i) (f i))).trans ?_
    exact le_of_eq (by ring)
  · have hv' : ensemble R (waves L x (centered f)) := by
      apply wave_cov h
      intro s j v
      have hh : averagePhase f (R s v) = averagePhase f v := by
        unfold averagePhase
        conv_lhs => rw [← Equiv.sum_comp s (fun t => f t (R s v))]
        simp only [hv]
      simp only [centered,Pi.sub_apply,hv,hh]
    have ht := weight_lower hr hb hv' i
    rw [show weight G L x (centered f) = weight G L x f from
      common_phase_weight G f (averagePhase f)] at ht
    exact ht

end LSM
