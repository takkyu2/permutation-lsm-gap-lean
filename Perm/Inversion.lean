module

public import Perm.Decompose

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function

theorem eig_ns {z : Vec} {a : ℝ} (ha : a ≠ 6) (h : eig a z) : ns z := by
  intro x
  have ht := Finset.sum_congr (s₁ := Finset.univ (α := G)) rfl fun s _ => h (x ∘ s)
  have he (j : Fin 6) : ∑ s : G, z ((x ∘ s) ∘ tr j) = ∑ s : G, z (x ∘ s) :=
    Equiv.sum_comp (Equiv.mulRight (tr j)) (fun s => z (x ∘ s))
  unfold K at ht
  rw [Finset.sum_comm] at ht
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum] at ht
  norm_num at ht
  exact ht.resolve_left (by exact_mod_cast Ne.symm ha)

theorem own_lower {z : Vec} {a : ℝ} (h : eig a z) : level 1000 a * sqMass z ≤ H 1000 z := by
  by_cases h0 : z = 0
  · rw [h0,sqMass_zero,mul_zero]
    simpa using energy_lower 0
  · exact (le_div_iff₀ (positive_mass h0)).mp (minimize h h0)

theorem lowest_eq : lowest 1000 = level 1000 (-2) := by
  have hw : ∃ z, eig (-2) z ∧ 0 < sqMass z := by
    simpa only [show content 3 = -2 from rfl, Int.cast_neg, Int.cast_ofNat] using nonempty 3
  obtain ⟨z,h,hz⟩ := hw
  apply le_antisymm
  · refine lower ⟨z,h,hz⟩ fun w hw hpos => ?_
    exact (le_div_iff₀ hpos).mp
      (minimize (eig_ns (by norm_num) hw) ((sqMass_iff _).mp hpos))
  · refine lower ⟨z,eig_ns (by norm_num) h,hz⟩ fun w hw _ => ?_
    rw [energy_sectors,norm_sectors,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h0 : j = 0
    · rw [h0,(proj_boson _).mpr hw,sqMass_zero,mul_zero]
      simpa using energy_lower 0
    refine (mul_le_mul_of_nonneg_right ?_ (sqMass_nn _)).trans (own_lower (proj_eig j w))
    obtain ⟨h1,h4⟩ := other_bounds
    have h2 := second_bounds.1
    have he := third_bound
    fin_cases j
    · exact (h0 rfl).elim
    · norm_num [content]; linarith
    · norm_num [content]; linarith
    · norm_num [content]
    · norm_num [content]; linarith

theorem inversion :
    lowest 1000 = level 1000 (-2) ∧
    level 1000 (-2) < -2006/1000 ∧
    -2006/1000 < level 1000 0 ∧ level 1000 0 ≤ -2 ∧
    -198/100 < level 1000 2 ∧ -198/100 < level 1000 (-6) := by
  exact ⟨lowest_eq,third_bound,by linarith [second_bounds.1],second_bounds.2,
    by linarith [other_bounds.1],by linarith [other_bounds.2]⟩

end LSM.BH
