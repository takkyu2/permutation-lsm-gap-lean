module

public import Perm.CircleProduct

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Pure

open Function
variable {M L : ℕ} [NeZero L]

variable {η : ℝ}

def common (M : ℕ) (η : ℝ) (i : Fin L) (x : X L) :=
  (1-η)/L * (∑ a : ZMod L, link M a i x) + η * link L 0 i x

omit [NeZero L] in
theorem edge_right (M : ℕ) (a : ZMod L) (i : Fin L) (x : X L) :
    link M a i x ≤ layer M a (hop i x) := by
  unfold link layer
  split_ifs <;> first | exact le_rfl | positivity

omit [NeZero L] in
theorem edge_left (M : ℕ) (a : ZMod L) (i : Fin L) (x : X L) :
    link M a i x ≤ layer M a x := by
  unfold link
  split <;> first | exact le_rfl | exact layer_nonneg _ _ _

theorem common_le (M : ℕ) (he : 0 < η) (hu : η ≤ 1) (i : Fin L) (x : X L) :
    common M η i x ≤ ψ M η x * ψ M η (hop i x) := by
  have h (y : X L) (h1 : ∀ a, link M a i x ≤ layer M a y)
      (h2 : link L 0 i x ≤ layer L 0 y) : common M η i x ≤ prob M η y := by
    rw [common,prob,show η/(L:ℝ)^L = η * layer L 0 y by rw [full_layer];ring]
    exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h1 a)
      (div_nonneg (sub_nonneg.mpr hu) (ppos L).le)) (mul_le_mul_of_nonneg_left h2 he.le)
  have hl := h x (fun _ => edge_left _ _ _ _) (edge_left _ _ _ _)
  have hr := h (hop i x) (fun _ => edge_right _ _ _ _) (edge_right _ _ _ _)
  rw [← ψ_sq _ he hu] at hl hr
  rcases le_total (ψ M η x) (ψ M η (hop i x)) with H|H
  · exact hl.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left H (ψ_pos _ he hu _).le)
  · exact hr.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right H (ψ_pos _ he hu _).le)

variable [NeZero M] {z : X L → ℂ}

theorem mixture_bound (h : M ≤ L) (he : 0 < η) (hu : η ≤ 1) (hz : meanZero z) :
    min (dispersion (k (M+M))) (dispersion (k L)) * (∑ x, prob M η x * ‖z x‖^2) ≤
    ∑ i, ∑ x, ψ M η x * ψ M η (hop i x) * jump z i x := by
  let d := min (dispersion (k (M+M))) (dispersion (k L))
  have ha (a : ZMod L) : d * (∑ x, layer M a x * ‖z x‖^2) ≤
      ∑ i, ∑ x, link M a i x * jump z i x :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun x _ =>
      mul_nonneg (layer_nonneg _ _ _) (sq_nonneg _))).trans (layer_bound h a hz)
  have hw := add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
      fun a _ => ha a) (div_nonneg (sub_nonneg.mpr hu) (ppos L).le))
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (min_le_right (dispersion (k (M+M))) (dispersion (k L))) (Finset.sum_nonneg fun x _ =>
      mul_nonneg (layer_nonneg L 0 x) (sq_nonneg (‖z x‖)))).trans (circular_bound hz)) he.le)
  rw [← Finset.mul_sum,Finset.sum_comm (s := Finset.univ (α := ZMod L))
    (t := Finset.univ (α := Fin L))] at hw
  simp_rw [Finset.sum_comm (s := Finset.univ (α := ZMod L))
    (t := Finset.univ (α := X L)) (f := fun a x => link M a _ x * jump z _ x)] at hw
  rw [expect M η (fun x => ‖z x‖^2)]
  refine le_trans (b := ∑ i, ∑ x, common M η i x * jump z i x) ?_
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (common_le M he hu i x) (sq_nonneg _))
  simp only [common,add_mul,mul_assoc,Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  unfold d at hw
  linarith only [hw]

end LSM.Pure
