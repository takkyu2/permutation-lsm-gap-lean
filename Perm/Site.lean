module

public import Perm.Ordering

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

variable {I : Type} [Fintype I] [DecidableEq I]

theorem all_pairs (z : Wave I) : exchanges z = siteExchange z := by
  have aux (p : Sym I) :
      (∑ i, ∑ j, ‖z (p * Equiv.swap i j) - z p‖^2) =
      ∑ i, ∑ j, ‖z (Equiv.swap i j * p) - z p‖^2 := by
    refine Fintype.sum_equiv p _ _ fun i => Fintype.sum_equiv p _ _ fun j => ?_
    rw [commute]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun p _ => aux p)
  simp only [exchanges,bond,siteExchange,sqMass,left,right,Pi.sub_apply,← Finset.sum_div]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := I)) (t := Finset.univ (α := Sym I))]
  rw [he]; ring

theorem only_constants {c : Sym I} {J ε : ℝ} (hj : 0 < J) (he : 0 < ε) (z : Wave I) :
    H c J ε z = 0 ↔ ∀ p, z p = z 1 := by
  constructor
  · intro h
    have hh : 0 ≤ J * cycle c z := mul_nonneg hj.le (sqMass_nn _)
    have hx : 0 ≤ exchanges z := div_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => bond_nn _ _ _) (by norm_num)
    have hz : exchanges z = 0 := by
      rw [H] at h
      exact le_antisymm (le_of_mul_le_mul_left (by linarith) he) hx
    have hn : ∑ i, ∑ j, bond z i j = 0 := by unfold exchanges at hz; linarith
    have hk (i j : I) : right (Equiv.swap i j) z = z := by
      have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg fun l _ => bond_nn z k l)).mp hn i (Finset.mem_univ _)
      exact (bond_zero_iff z i j).mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun l _ => bond_nn z i l)).mp ht j (Finset.mem_univ _))
    intro p
    refine p.swap_induction_on' rfl ?_
    intro s i j _ ih
    exact (congrFun (hk i j) s).trans ih
  · intro h
    have h0 (s) : right s z = z := funext fun p => (h _).trans (h p).symm
    have h1 : left c z = z := funext fun p => (h _).trans (h p).symm
    simp [H,cycle,exchanges,bond,h0,h1]

theorem site_identity (c : Sym I) (J ε : ℝ) (z : Wave I) :
    H c J ε z = J * sqMass (left c z - z) + ε * siteExchange z := by
  rw [H,cycle,all_pairs]

end LSM.Ring
