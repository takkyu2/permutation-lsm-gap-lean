module

public import Perm.Minimal

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

variable {I : Type} [Fintype I] [DecidableEq I]

variable {z : Wave I} {S : Finset I}

def inside (S : Finset I) (z : Wave I) := (∑ i ∈ S, ∑ j ∈ S, bond z i j) / 2

theorem bond_formula (z : Wave I) (i j : I) :
    bond z i j = sqMass z - (∑ p, right (Equiv.swap i j) z p * conj (z p)).re := by
  let g := Equiv.swap i j
  have hh : sqMass (right g z - z) =
      sqMass z - 2 * (∑ p, right g z p * conj (z p)).re + sqMass (right g z) := by
    simp only [sqMass,Complex.re_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [Pi.sub_apply,norm_sub_rev,norm_sub_sq (𝕜 := ℝ),Complex.inner,RCLike.re_to_real]
  change sqMass (right g z - z) / 2 = _
  rw [hh,mass_right]
  ring

theorem harmonic_row (hh : harmonic S z) {i : I} (hi : i ∈ S) :
    ∑ j ∈ Sᶜ, bond z i j = ((Fintype.card I : ℝ) - S.card + 1) * sqMass z := by
  have ht : ∑ j ∈ (S.erase i)ᶜ, (∑ p, right (Equiv.swap i j) z p * conj (z p)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro p _
    have hz := congrFun (hh i hi) p
    rw [eraseSum, Finset.sum_apply] at hz
    rw [← Finset.sum_mul,hz,Pi.zero_apply,zero_mul]
  have hr : ∑ j ∈ (S.erase i)ᶜ, bond z i j = ((Fintype.card I : ℝ) - S.card + 1) * sqMass z := by
    simp only [bond_formula,Finset.sum_sub_distrib,← Complex.re_sum, ht,Complex.zero_re,sub_zero,
      Finset.sum_const,nsmul_eq_mul,Finset.card_compl]
    rw [Nat.cast_sub (Finset.card_le_univ _),
      Finset.card_erase_of_mem hi,Nat.cast_sub (Finset.card_pos.mpr ⟨i,hi⟩),Nat.cast_one]
    ring
  rw [erase_set,Finset.sum_insert (by simpa using hi),bond_self,zero_add] at hr
  exact hr

theorem outside_zero (hu : uses S z) {i j : I} (hi : i ∈ Sᶜ) (hj : j ∈ Sᶜ) :
    bond z i j = 0 := by
  rw [bond_zero_iff]
  funext p
  apply hu
  intro k hk
  rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne
    (fun e : k = i => Finset.mem_compl.mp hi (e ▸ hk))
    (fun e : k = j => Finset.mem_compl.mp hj (e ▸ hk))]

theorem split_exchange (hu : uses S z) (hh : harmonic S z) :
    exchanges z = (S.card:ℝ) * (Fintype.card I - S.card + 1) * sqMass z + inside S z := by
  let B := fun (U W : Finset I) => ∑ i ∈ U, ∑ j ∈ W, bond z i j
  have h1 : B Sᶜ Sᶜ = 0 := Finset.sum_eq_zero fun _ hi =>
    Finset.sum_eq_zero fun _ hj => outside_zero hu hi hj
  have h2 : B S Sᶜ = (S.card:ℝ) * (Fintype.card I - S.card + 1) * sqMass z := by
    rw [show B S Sᶜ = _ from Finset.sum_eq_card_nsmul (fun _ h => harmonic_row hh h)]
    rw [nsmul_eq_mul,mul_assoc]
  have h3 : B Sᶜ S = B S Sᶜ := by
    unfold B
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => bond_swap z _ _
  have ht : (∑ i, ∑ j, bond z i j) = B S S + B S Sᶜ + (B Sᶜ S + B Sᶜ Sᶜ) := by
    simp only [B,← Finset.sum_add_distrib,Finset.sum_add_sum_compl]
  unfold exchanges
  rw [ht,h1,h3,h2]
  change _ = _ + B S S / 2
  ring

theorem inside_nn (S : Finset I) (z : Wave I) : 0 ≤ inside S z :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => bond_nn _ _ _) (by norm_num)

theorem inside_zero (h : inside S z = 0) {i j : I} (hi : i ∈ S) (hj : j ∈ S) :
    right (Equiv.swap i j) z = z := by
  rw [← bond_zero_iff]
  have ht : ∑ k ∈ S, ∑ l ∈ S, bond z k l = 0 := by simpa [inside] using h
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (s := S)
    (fun k _ => Finset.sum_nonneg (s := S) fun l _ => bond_nn z k l)).mp ht i hi
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => bond_nn z i l)).mp hh j hj

theorem inside_pair {i j : I} (hs : right (Equiv.swap i j) z = z) :
    inside {i,j} z = 0 := by
  by_cases e : i = j
  · simp [inside,e]
  · simp [inside,e, (bond_zero_iff z i j).mpr hs, show bond z j i = 0 from
      (bond_swap z j i).trans ((bond_zero_iff z i j).mpr hs)]

end LSM.Ring
