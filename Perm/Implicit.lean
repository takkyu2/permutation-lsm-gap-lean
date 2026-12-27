module

public import Perm.Dirichlet

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem solve_chart (F : X → X) (p : X) (hc : ContDiff ℝ 2 F)
    (h : ∀ v, HasDerivAt (fun t : ℝ => F (p + t • v)) 0 0 → v = 0) :
    ∃ Y : X → X, Y (F p) = p ∧ ContDiffAt ℝ 2 Y (F p) ∧
      ∀ᶠ y in 𝓝 (F p), F (Y y) = y := by
  let D := fderiv ℝ F p
  have hd : HasFDerivAt F D p := (hc.differentiable (by norm_num) p).hasFDerivAt
  have hin : Function.Injective D.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply h
    change D v = 0 at hv
    have hv' : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
    have hf : HasFDerivAt F D (p + (0:ℝ) • v) := by simpa using hd
    simpa only [Function.comp_def,hv] using hf.comp_hasDerivAt 0 hv'
  let e := (LinearEquiv.ofInjectiveEndo D.toLinearMap hin).toContinuousLinearEquiv
  have he : HasFDerivAt F (e : X →L[ℝ] X) p := hd
  have hs := hc.contDiffAt.hasStrictFDerivAt he (by norm_num)
  exact ⟨_,hs.localInverse_apply_image,hc.contDiffAt.to_localInverse he (by norm_num),
    hs.eventually_right_inverse⟩
end

variable {V A : Type} [Fintype V] [Fintype A]
variable (G : Net V A) (d : A → ℝ)

abbrev Param (V : Type) := ℝ × (V → ℂ) × ℂ

def chart (x : Param V) : Param V :=
  (x.1, fun i => lap G d x.1 x.2.1 i - x.2.2 * G.μ i * x.2.1 i, expect G x.2.1)

def start (V : Type) : Param V := (0,1,0)
def target (a : ℝ) : Param V := (a,0,1)

theorem chart_start : chart G d (start V) = target 0 := by
  simp [start,chart,target,lap,edge,diff,show (fun _ : V => (0:ℂ)) = 0 from rfl]

theorem chart_smooth : ContDiff ℝ 2 (chart G d) := by
  have hv (i : V) (e : A) (x : ℝ) :
      (if G.v e = i then conj (cis x) else 0) = (if G.v e = i then (1:ℂ) else 0) * cis (-x) := by
    rw [cis_neg]; split <;> simp
  unfold chart lap edge diff expect
  simp only [hv]
  unfold cis
  have hof : ContDiff ℝ 2 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop (disch := assumption)

theorem lap_center (z : V → ℂ) (c : ℂ) (i : V) :
    lap G d 0 (1 + c • z) i = c * lap G d 0 z i := by
  simp only [lap, edge, diff, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, zero_mul,
    cis_zero, one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem chart_kernel (w : Param V)
    (hw : HasDerivAt (fun t : ℝ => chart G d (start V + t • w)) 0 0) : w = 0 := by
  rcases w with ⟨b,z,c⟩
  have he := (ContinuousLinearMap.fst ℝ ℝ ((V → ℂ) × ℂ)).hasFDerivAt.comp_hasDerivAt 0 hw
  change HasDerivAt (fun t : ℝ => 0 + t*b) 0 0 at he
  have hb := he.unique (((hasDerivAt_id' 0).mul_const b).const_add 0)
  rw [one_mul] at hb
  subst b
  let L : V → ℂ := fun i => lap G d 0 z i - c * G.μ i
  have hz : HasDerivAt (fun t : ℝ => chart G d (start V + t • ((0,z,c) : Param V)))
      ((0,L,expect G z) : Param V) 0 := by
    have hz0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp
    have eq : ∀ t : ℝ, chart G d (start V + t • ((0,z,c) : Param V)) =
        (0, (fun i => (t : ℂ) * lap G d 0 z i - ((t : ℂ) * c) * G.μ i * (1 + t * z i)),
          1 + (t : ℂ) * expect G z) := by
      intro t
      have ht : t • z = (t:ℂ) • z := by ext i; simp [Complex.real_smul]
      simp only [chart, start, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        mul_zero, zero_add, ht, Complex.real_smul, lap_center, Pi.add_apply, Pi.one_apply,
        Pi.smul_apply, smul_eq_mul, Prod.mk.injEq, true_and]
      simp only [expect, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        mul_one, Finset.sum_add_distrib, ← Complex.ofReal_sum, G.prob, Complex.ofReal_one,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [eq]
    refine (hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk (hasDerivAt_pi.mpr ?_) ?_)
    · intro i
      simpa [L] using (hz0.mul_const (lap G d 0 z i)).fun_sub
        (((hz0.mul_const c).mul_const (G.μ i:ℂ)).fun_mul ((hz0.mul_const (z i)).const_add 1))
    · simpa using (hz0.mul_const (expect G z)).const_add 1
  have hk := hz.unique hw
  have hl : L = 0 := congrArg (fun w : Param V => w.2.1) hk
  have hm : expect G z = 0 := congrArg (fun w : Param V => w.2.2) hk
  have hla (i : V) : lap G d 0 z i = c * G.μ i := sub_eq_zero.mp (congrFun hl i)
  have hc := lap_form G d 0 1 z
  simp only [hla, Pi.one_apply, map_one, one_mul, ← Finset.mul_sum, ← Complex.ofReal_sum,
    G.prob, Complex.ofReal_one, mul_one, diff, zero_mul, cis_zero, sub_self, map_zero, mul_zero,
    Finset.sum_const_zero] at hc
  have hf := form_self G d 0 z
  simp only [hla, hc, zero_mul, mul_zero, Finset.sum_const_zero, form_zero] at hf
  have hv := kernel_zero G (Complex.ofReal_eq_zero.mp hf.symm) hm
  rw [hv,hc]
  rfl

theorem branch :
    ∃ (z : ℝ → V → ℂ) (l : ℝ → ℂ), z 0 = 1 ∧ l 0 = 0 ∧
    ContDiffAt ℝ 2 z 0 ∧ ContDiffAt ℝ 2 l 0 ∧
    ∀ᶠ a in 𝓝 0, expect G (z a) = 1 ∧
      ∀ i, lap G d a (z a) i = l a * G.μ i * z a i := by
  obtain ⟨Y,hy,hc,he⟩ :=
    solve_chart _ _ (chart_smooth G d) (chart_kernel G d)
  rw [chart_start] at hy hc he
  have ht : ContDiff ℝ 2 (target (V := V)) := by unfold target; fun_prop
  have hd : ContDiffAt ℝ 2 (Y ∘ target) 0 := hc.comp _ ht.contDiffAt
  refine ⟨_,_,?_,?_,hd.snd.fst,hd.snd.snd,?_⟩
  · exact congrArg (fun x : Param V => x.2.1) hy
  · exact congrArg (fun x : Param V => x.2.2) hy
  filter_upwards [ht.continuous.continuousAt.eventually he] with a ha
  have hh : (Y (target a)).1 = a := congrArg Prod.fst ha
  refine ⟨congrArg (fun x : Param V => x.2.2) ha, ?_⟩
  intro i
  have hk : lap G d (Y (target a)).1 (Y (target a)).2.1 i -
      (Y (target a)).2.2 * G.μ i * (Y (target a)).2.1 i = 0 :=
    congrArg (fun x : Param V => x.2.1 i) ha
  rw [hh] at hk
  exact sub_eq_zero.mp hk

end LSM
