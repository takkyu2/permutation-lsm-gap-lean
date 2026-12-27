module

public import Perm.Fourier

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM

variable {ι : Type} [Fintype ι]

theorem mass_add_sub (x y : ι → ℂ) :
    sqMass (x+y) + sqMass (x-y) = 2 * (sqMass x + sqMass y) := by
  simp only [sqMass,Pi.add_apply, Pi.sub_apply,← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => parallelogram_law_with_norm ℂ _ _

theorem sqMass_nn (x : ι → ℂ) : 0 ≤ sqMass x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem sqMass_zero : sqMass (0 : ι → ℂ) = 0 := by simp [sqMass]

theorem sqMass_iff (x : ι → ℂ) : 0 < sqMass x ↔ x ≠ 0 :=
  ⟨fun h e => by simp [e] at h, positive_mass⟩

theorem smul_ratio {B : (ι → ℂ) → ℝ}
    (hs : ∀ (z : ι → ℂ) (c : ℂ), B (c • z) = ‖c‖^2 * B z)
    (x : ι → ℂ) {c : ℂ} (hc : c ≠ 0) :
    B (c • x) / sqMass (c • x) = B x / sqMass x := by
  rw [hs,sqMass_smul,mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]

theorem least_ratio (S : Submodule ℂ (ι → ℂ)) {B : (ι → ℂ) → ℝ}
    (hc : Continuous B) (hs : ∀ z (c : ℂ), B (c • z) = ‖c‖^2 * B z)
    (hne : ∃ x ∈ S, x ≠ 0) :
    ∃ x ∈ S, x ≠ 0 ∧ ∀ y ∈ S, (B x / sqMass x) * sqMass y ≤ B y := by
  let D := Metric.sphere (0 : ι → ℂ) 1 ∩ (S : Set (ι → ℂ))
  have hd : IsCompact D := (isCompact_sphere _ _).inter_right S.isClosed_of_finiteDimensional
  have normed (z : ι → ℂ) (hz : z ∈ S) (h0 : z ≠ 0) : (‖z‖ : ℂ)⁻¹ • z ∈ D :=
    ⟨by rw [Metric.mem_sphere,dist_zero_right]; exact norm_smul_inv_norm (𝕜 := ℂ) h0, S.smul_mem _ hz⟩
  obtain ⟨v,hv,hv0⟩ := hne
  have nz (x : ι → ℂ) (hx : x ∈ D) : x ≠ 0 := by
    intro he
    have hh := hx.1
    simp [he] at hh
  have hh : ContinuousOn (fun x => B x / sqMass x) D :=
    hc.continuousOn.div (by unfold sqMass; fun_prop) (fun x hx => (positive_mass (nz x hx)).ne')
  obtain ⟨x,hx,hm⟩ := hd.exists_isMinOn ⟨_,normed v hv hv0⟩ hh
  refine ⟨x,hx.2,nz x hx,?_⟩
  intro y hy
  by_cases hz : y = 0
  · rw [hz,sqMass_zero,mul_zero]
    have he := hs y 0
    simp at he
    exact he.symm.le
  · have ht : B x / sqMass x ≤ B ((‖y‖ : ℂ)⁻¹ • y) / sqMass ((‖y‖ : ℂ)⁻¹ • y) :=
      hm (normed y hy hz)
    rw [smul_ratio hs y (inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hz))] at ht
    exact (le_div_iff₀ (positive_mass hz)).mp ht

theorem least_attains (S : Submodule ℂ (ι → ℂ)) {B : (ι → ℂ) → ℝ}
    (hc : Continuous B) (hs : ∀ z (c : ℂ), B (c • z) = ‖c‖^2 * B z)
    (hne : ∃ x ∈ S, x ≠ 0) :
    ∃ x ∈ S, x ≠ 0 ∧ B x = bottom sqMass B (fun z => z ∈ S) * sqMass x ∧
      ∀ y ∈ S, bottom sqMass B (fun z => z ∈ S) * sqMass y ≤ B y := by
  obtain ⟨x,hx,hz,hb⟩ := least_ratio S hc hs hne
  have hh : bottom sqMass B (fun z => z ∈ S) = B x / sqMass x := by
    apply le_antisymm
    · refine csInf_le ⟨B x / sqMass x,?_⟩ ⟨x,hx,positive_mass hz,rfl⟩
      rintro _ ⟨y,hy,hw,rfl⟩
      exact (le_div_iff₀ hw).mpr (hb y hy)
    · exact lower ⟨x,hx,positive_mass hz⟩ fun y hy _ => hb y hy
  rw [hh]
  exact ⟨x,hx,hz, (div_mul_cancel₀ _ (positive_mass hz).ne').symm,hb⟩

theorem null_sum {J : Type} (S : Submodule ℂ (ι → ℂ)) {B : (ι → ℂ) → ℝ} {l : ℝ}
    (h0 : B 0 = 0) (hp : ∀ x y, B (x+y) + B (x-y) = 2 * (B x + B y))
    (hl : ∀ x ∈ S, l * sqMass x ≤ B x) (t : Finset J) (f : J → ι → ℂ)
    (hf : ∀ i ∈ t, f i ∈ S ∧ B (f i) = l * sqMass (f i)) :
    (∑ i ∈ t, f i) ∈ S ∧ B (∑ i ∈ t, f i) = l * sqMass (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [h0]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨hx,he⟩ := hf a (Finset.mem_insert_self _ _)
    obtain ⟨hy,hk⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hua := S.add_mem hx hy
    have hus := S.sub_mem hx hy
    refine ⟨hua,?_⟩
    have ht := congrArg (l * ·) (mass_add_sub (f a) (∑ i ∈ t, f i))
    linarith only [hp (f a) (∑ i ∈ t, f i),he,hk,hl _ hua,hl _ hus,ht]

end LSM
