module

public import Perm.BHGraph

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function Relation

def dark : Submodule ℂ Vec where
  carrier := {z | ns z}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro z w hz hw x
    simp only [Pi.add_apply,Finset.sum_add_distrib,hz x,hw x,add_zero]
  smul_mem' := by
    intro c z hz x
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hz x,mul_zero]

theorem strict (U : ℝ) : baseEnergy U < lowest U := by
  obtain ⟨p,_,hp,_,_,_,he,hl⟩ := ground U
  have hc : Continuous (H U) := by rw [← graph_eq];exact Raw.energy_cont _ _ _
  have hs : ∀ z (c : ℂ), H U (c • z) = ‖c‖^2 * H U z := by
    rw [← graph_eq];exact Raw.energy_scale _ _ _
  obtain ⟨z,hz,h0,hq,_⟩ := least_attains dark hc hs
    ⟨first,eig_ns (by norm_num) free_mode.1,free_mode.2.1⟩
  change H U z = lowest U * sqMass z at hq
  apply lt_of_mul_lt_mul_right _ (sqMass_nn z)
  rw [← hq]
  apply lt_of_le_of_ne (hl z)
  intro h
  obtain ⟨c,rfl⟩ := he z h.symm
  apply h0
  funext x
  have hh := (show ns _ from hz) x
  simp only [Pi.smul_apply,smul_eq_mul,Raw.amp,hp,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

theorem symmetric_level (U : ℝ) : level U 6 = baseEnergy U := by
  obtain ⟨p,_,hp,_,hm,he,_,hl⟩ := ground U
  have hz : eig 6 (Raw.amp p) := by
    intro x
    simp only [K,Raw.amp,hp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have hn : 0 < sqMass (Raw.amp p) := by rw [hm];norm_num
  apply le_antisymm
  · have hh := Raw.bottom_trial (graph U) 0 0 hz hn
    rw [graph_eq,he,hm,div_one] at hh
    exact hh
  · exact lower ⟨_,hz,hn⟩ fun z _ _ => hl z

theorem free_base : baseEnergy 0 = -8 := by
  obtain ⟨_,_,_,_,_,_,_,hl⟩ := ground 0
  have he (z : Vec) : -8 * sqMass z ≤ H 0 z := by
    have ht : 0 ≤ ∑ i, jumps z (i,true) := Finset.sum_nonneg fun _ _ => sqMass_nn _
    linarith only [free_form z,ht]
  have hn := positive_mass (show (1:Vec) ≠ 0 from one_ne_zero)
  apply le_antisymm
  · apply le_of_mul_le_mul_right _ hn
    refine (hl 1).trans (le_of_eq ?_)
    have hj (d : D) : jumps 1 d = 0 := by rw [jumps,show (1:Vec) ∘ shift d = 1 from rfl,
      sub_self,sqMass_zero]
    have ht := free_form 1
    simp only [hj,Finset.sum_const_zero] at ht
    linarith only [ht]
  · exact lower ⟨1,trivial,hn⟩ fun z _ _ => he z

end LSM.BH
