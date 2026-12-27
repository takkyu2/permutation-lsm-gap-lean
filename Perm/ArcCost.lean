module

public import Perm.Exceptional

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Pure

open Function
variable {M L : ℕ} [NeZero L]

variable {δ η : ℝ} [NeZero M]

theorem row_bound (h : M ≤ L) (hd : 0 < δ) (he : 0 < η) (hu : η ≤ 1)
    (hh : η = δ^2) (i j : Fin L) :
    ∑ x, weighted M η i j x ≤
      (1 / (L:ℝ))^2 + (2*δ + (L:ℝ)^2 * tail M L) * (2*(L:ℝ)+1)^2 := by
  have ha := Finset.sum_le_sum (s := Finset.univ) fun x _ => edge_bound h hd he hu hh i j x
  have hs : ∑ x, prob M η (hop j x) = 1 :=
    (Equiv.sum_comp (hop j) (prob M η)).trans (prob_mass h η)
  have hc : Fintype.card (X L) = L^L := by simp [X,ZMod.card]
  simp only [rare,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← Finset.sum_div,prob_mass h,hs,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,Nat.cast_pow] at ha
  rw [mul_div_cancel_left₀ δ (pow_ne_zero _ (ppos L).ne'),show (1+1:ℝ)/2 = 1 by norm_num,one_mul,mul_one,← two_mul δ] at ha
  exact ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (count_bound h j)) (sq_nonneg _)))

theorem curvature_estimate (h : M ≤ L) (hd : 0 < δ) (he : 0 < η) (hu : η ≤ 1)
    (hh : η = δ^2) (i : Fin L) :
    0 ≤ bend (ψ M η) i ∧ bend (ψ M η) i ≤
      2/(L:ℝ) + 2*L * (2*δ + (L:ℝ)^2 * tail M L) * (2*(L:ℝ)+1)^2 := by
  let p := ψ M η (L := L)
  have hp := ψ_pos (L := L) M he hu
  have hm := wave_mass h he hu
  let G := Raw.network (hamiltonian p) p hp hm
  have hh' : bend p i = curvature G (disp i) := by
    have hE : E p i = Raw.E (hamiltonian p) (disp i) := funext fun a => by
      rw [E,energy_eq,Raw.E]
    rw [bend,hE]
    exact Raw.bend_eq _ hp hm (ground_equation hp) _
  rw [show bend (ψ M η) i = _ from hh']
  constructor
  · obtain ⟨f,_,_,hc,_⟩ := LSM.metric_exact G (disp i)
    rw [hc]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ =>
      mul_nonneg (G.wpos e).le (sq_nonneg _))
  · have hh0 := curvature_le G (disp i) (correct M i)
    refine (show curvature G (disp i) ≤ 2 * cost G (disp i) (correct M i)
      from by linarith only [hh0]).trans ?_
    have hc : cost G (disp i) (correct M i) = ∑ j, ∑ x, weighted M η i j x := by
      simp only [cost,weighted,G,p,Raw.network,hamiltonian,Fintype.sum_prod_type,one_mul]
    have ht := Finset.sum_le_sum (s := Finset.univ) fun j _ => row_bound h hd he hu hh i j
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    rw [hc]
    refine (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq ?_)
    have hl := ppos L
    field_simp

end LSM.Pure
