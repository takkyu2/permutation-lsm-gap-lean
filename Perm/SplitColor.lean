module

public import Perm.Transfer

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Raw

variable {V A : Type} [Fintype V] [Fintype A] [Nonempty V]

variable {I : Type} [Fintype I] [DecidableEq I] {H : Hopping V A} {R : Relabel I V}
  {i : I} {T : Sym V} {q : ℝ}

def average (R : Relabel I V) (z : V → ℂ) := mean (fun s => z ∘ R s)

omit [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V] in
theorem color_single (s : Sym I) : color {i} s ↔ s i = i := by
  simp only [color,Finset.mem_singleton]
  exact ⟨fun h => (h i).mpr rfl,fun h j => by simpa only [h] using (s.injective.eq_iff (a := j) (b := i))⟩

omit [Fintype V] [Nonempty V] in
theorem split_state (hc : ∀ s v, R s (T v) = T (R s v)) {z : V → ℂ}
    (hz : twoColor R T {i} q z) :
    Bmom R T q (average R z) ∧ Smom R T i q (z - average R z) := by
  have hb (s : Sym I) : average R z ∘ R s = average R z := by
    funext v
    conv_rhs => rw [average,← mean_equiv (Equiv.mulRight s)]
    simp only [average,Function.comp_apply,mean,Pi.smul_apply,Finset.sum_apply,
      Equiv.coe_mulRight,map_mul,Equiv.Perm.mul_apply]
  have ht (v : V) : average R z (T v) = cis q * average R z v := by
    simp only [average,mean,Pi.smul_apply,Finset.sum_apply,Function.comp_apply,hc,hz.2,
      smul_eq_mul,← Finset.mul_sum]
    ring
  refine ⟨⟨fun s v => congrFun (hb s) v,ht⟩,⟨?_,?_⟩,?_⟩
  · have he : (fun s => (z - average R z) ∘ R s) = fun s => z ∘ R s - average R z := by
      funext s
      change z ∘ R s - average R z ∘ R s = _
      rw [hb]
    rw [he,mean_sub,mean_const];exact sub_self _
  · intro s hs
    funext v
    simp only [Function.comp_apply,Pi.sub_apply,hz.1 s ((color_single _).mpr hs)]
    rw [show average R z (R s v) = _ from congrFun (hb s) v]
  · intro v
    rw [Pi.sub_apply,hz.2,ht,Pi.sub_apply,mul_sub]

theorem split_energy (h : ∀ s, moves H 0 0 (R s)) (z : V → ℂ) :
    sqMass (z-average R z) = sqMass z - sqMass (average R z) ∧
    energy H 0 0 (z-average R z) = energy H 0 0 z - energy H 0 0 (average R z) := by
  obtain ⟨K,ω,hk,he⟩ := operator h
  let L := labels R
  have hB : boson L (pack z) = pack (average R z) := pack_mean R z
  have hm := sq_residual L (pack z)
  rw [hB,show pack z - pack (average R z) = pack (z-average R z) from rfl,
    pack_norm,pack_norm,pack_norm] at hm
  refine ⟨hm,?_⟩
  have hK (x) : K (boson L x) = boson L (K x) := by
    simp only [boson,mean,map_smul,map_sum,L,hk.inv]
  have hs (x) : en K (x-boson L x) = en K x - en K (boson L x) := by
    have hh : ⟪x,K (boson L x)⟫_ℂ = ⟪boson L x,K x⟫_ℂ := by rw [hK,boson_self]
    have ht : ⟪boson L x,K (boson L x)⟫_ℂ = ⟪boson L x,K x⟫_ℂ := by
      rw [hK,inner_fixed (boson_fixed L x)]
    simp only [en,map_sub,inner_sub_left,inner_sub_right,ht,hh,Complex.sub_re]
    ring
  have hh := hs (pack z)
  rw [hB,show pack z - pack (average R z) = pack (z-average R z) from rfl,he,he,he,hm] at hh
  linarith only [hh]

theorem rayleigh_lower (H : Hopping V A) {P : (V → ℂ) → Prop} {z : V → ℂ} (hp : P z) :
    bottom sqMass (energy H 0 0) P * sqMass z ≤ energy H 0 0 z := by
  by_cases hz : z = 0
  · subst z; simp [energy]
  · exact (le_div_iff₀ (positive_mass hz)).mp (bottom_trial H 0 0 hp (positive_mass hz))

theorem min_color (h : ∀ s, moves H 0 0 (R s)) (hc : ∀ s v, R s (T v) = T (R s v))
    (hb : ∃ z, Bmom R T q z ∧ z ≠ 0) (hs : ∃ z, Smom R T i q z ∧ z ≠ 0) :
    energyGap H (twoColor R T {i} q) =
      min (energyGap H (Bmom R T q)) (energyGap H (Smom R T i q)) := by
  let W := twoColor R T {i} q
  let f := fun P => bottom sqMass (energy H 0 0) P
  have hb' (z) (hz : Bmom R T q z) : W z := symmetric_included hz.1 hz.2
  have hs' (z) (hz : Smom R T i q z) : W z :=
    ⟨fun s h v => congrFun (hz.1.2 s ((color_single _).mp h)) v,hz.2⟩
  have le {P} (hne : ∃ z, P z ∧ z ≠ (0:V → ℂ)) (hp : ∀ z, P z → W z) : f W ≤ f P := by
    obtain ⟨x,hx,h0⟩ := hne
    exact lower ⟨x,hx,positive_mass h0⟩ fun z hz _ => rayleigh_lower H (hp z hz)
  suffices f W = min (f (Bmom R T q)) (f (Smom R T i q)) by
    change f W - E₀ H = min (f _ - E₀ H) (f _ - E₀ H)
    rw [this,min_sub_sub_right]
  refine le_antisymm (le_min (le hb hb') (le hs hs')) ?_
  obtain ⟨x,hx,h0⟩ := hb
  refine lower ⟨x,hb' x hx,positive_mass h0⟩ ?_
  intro z hz _
  obtain ⟨ha,ht⟩ := split_state hc hz
  obtain ⟨hm,he⟩ := split_energy h z
  let b := f (Bmom R T q)
  let s := f (Smom R T i q)
  have h1 := (mul_le_mul_of_nonneg_right (min_le_left b s)
    (sqMass_nn (average R z))).trans (rayleigh_lower H ha)
  have h2 := (mul_le_mul_of_nonneg_right (min_le_right b s)
    (sqMass_nn (z-average R z))).trans (rayleigh_lower H ht)
  rw [hm,he] at h2
  change min b s * sqMass z ≤ energy H 0 0 z
  linarith only [h1,h2]

end LSM.Raw
