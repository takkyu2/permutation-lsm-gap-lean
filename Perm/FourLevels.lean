module

public import Perm.Four
public import Perm.Exhaust

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

open BH

theorem lap_four (z : Small) (p : G) :
    lap z p = 2 * (6 * z p - ∑ j, z (p * tr j)) := by
  let t (i j : BH.I) := z (p * Equiv.swap i j)
  have hd (i : BH.I) : t i i = z p := by
    unfold t
    rw [Equiv.swap_self,show Equiv.refl BH.I = (1:G) from rfl,mul_one]
  have hs (i j : BH.I) : t i j = t j i := by unfold t;rw [Equiv.swap_comm]
  change (∑ i, ∑ j, (z p - t i j)) = _
  rw [Fin.sum_univ_six]
  change _ = 2 * (6 * z p - (t 0 1 + t 0 2 + t 0 3 + t 1 2 + t 1 3 + t 2 3))
  simp only [Fin.sum_univ_four,hd]
  rw [hs 1 0,hs 2 0,hs 3 0,hs 2 1,hs 3 1,hs 3 2]
  ring

theorem four_iff (z : Small) (a : ℝ) : four a z ↔ spectrum (6-a) z := by
  constructor
  · intro h p
    rw [lap_four,h];push_cast;ring
  · intro h p
    have he := h p
    rw [lap_four] at he
    push_cast at he
    linear_combination -he/2

theorem four_st (z : Small) : four 2 z ↔ z ∈ sector ST := by
  rw [four_iff,st_iff (by decide),Fintype.card_fin];norm_num

theorem four_pair (z : Small) : four 0 z ↔ z ∈ sector Pair := by
  rw [four_iff,pair_iff (by decide),Fintype.card_fin];norm_num

theorem standard4 : low4 2 = 10 := by
  rw [low4,show four 2 = fun z : Small => z ∈ sector ST from
    funext fun z => propext (four_st z)]
  exact four_sites.1

theorem pair4 : low4 0 = 6 := by
  rw [low4,show four 0 = fun z : Small => z ∈ sector Pair from
    funext fun z => propext (four_pair z)]
  exact four_sites.2.1

theorem scalar4 {a b : ℝ} {v : Small} (hv : four a v) (hne : v ≠ 0)
    (hc : cycle (rot 1) v = b * sqMass v)
    (hl : ∀ z, four a z → b * sqMass z ≤ cycle (rot 1) z) :
    low4 a = 3 * b + (6-a) := by
  have hw := positive_mass hne
  apply le_antisymm
  · refine (trial (W := sqMass) (P := four a)
      (H_nonneg (rot 1) (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (0:ℝ) ≤ 1)) hv hw).trans
      ((div_le_iff₀ hw).mpr ?_)
    rw [Ring.H,hc,four_exchange hv]
    exact le_of_eq (by ring)
  · refine lower ⟨_,hv,hw⟩ fun z hz _ => ?_
    rw [Ring.H,four_exchange hz]
    linarith only [hl z hz]

theorem sign4 : low4 (-6) = 24 := by
  let v : Small := fun p => chi 4 (0,p)
  have hv : four (-6) v := by
    have he : central (-6) (chi 4) := by
      simpa only [show content 4 = -6 from rfl, Int.cast_neg,Int.cast_ofNat] using chi_central 4
    exact fun p => he (0,p)
  have hne : v ≠ 0 := fun h => chi_ne 4 (funext fun b => congrFun h b.2)
  rw [scalar4 hv hne (sign_cycle hv) (fun _ h => (sign_cycle h).ge)]
  norm_num

theorem third4 : low4 (-2) = 8 := by
  let v : Small := fun p => induced 3 (0,p)
  have hv : four (-2) v := by
    have he : central (-2) (induced 3) := by
      simpa only [show content 3 = -2 from rfl, Int.cast_neg,Int.cast_ofNat] using induced_central 3
    exact fun p => he (0,p)
  have hne : v ≠ 0 := fun h => induced_ne 3 (Or.inr rfl) (funext fun b => congrFun h b.2)
  have hc : cycle (rot 1) v = 0 * sqMass v := by
    have hh : left (rot 1) v = v := funext fun p => induced_flat 3 0 1 (0,p)
    rw [cycle,hh,sub_self,sqMass_zero,zero_mul]
  rw [scalar4 hv hne hc (fun _ _ => by rw [zero_mul];exact sqMass_nn _)]
  norm_num

theorem trivial4 : low4 6 = 0 := by
  let v : Small := fun _ => 1
  have hv : four 6 v := by intro p; simp [v]
  have hne : v ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have hc : cycle (rot 1) v = 0 * sqMass v := by
    rw [cycle,show left (rot 1) v = v from rfl,sub_self,sqMass_zero,zero_mul]
  rw [scalar4 hv hne hc (fun _ _ => by rw [zero_mul];exact sqMass_nn _)]
  norm_num

theorem all_four :
    low4 6 = 0 ∧ low4 2 = 10 ∧ low4 0 = 6 ∧ low4 (-2) = 8 ∧ low4 (-6) = 24 :=
  ⟨trivial4,standard4,pair4,third4,sign4⟩

end LSM.Ring
