module

public import Perm.ArcPath

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Pure

open Function
variable {M L : ℕ} [NeZero L]

omit [NeZero L] in
theorem shift_step (x : X L) (i : Fin L) (a : ZMod L) :
    hop i (update x i a) = update x i (a+1) := by
  funext j
  by_cases h : j = i
  · subst j; simp [hop_apply]
  simp [hop_apply,h]

theorem circular (z : X L → ℂ) (i : Fin L) :
    dispersion (k L) * sqMass (z - Fiber.avg i z) ≤ ∑ x, jump z i x := by
  have h (x : X L) : dispersion (k L) *
      (∑ a, ‖(z-Fiber.avg i z) (update x i a)‖^2) ≤ ∑ a, jump z i (update x i a) := by
    have hh := Cyclic.poincare _ (Fiber.centered i z x)
    refine hh.trans (le_of_eq ?_)
    simp only [Cyclic.cost,cis_zero,one_mul,Pi.sub_apply,Fiber.avg_update,
      sub_sub_sub_cancel_right,jump,shift_step]
  have he := Finset.sum_le_sum (s := Finset.univ) fun x _ => h x
  rw [← Finset.mul_sum,Fiber.sum_update i (fun x => ‖(z-Fiber.avg i z) x‖^2),
    Fiber.sum_update i (jump z i),nsmul_eq_mul,nsmul_eq_mul,mul_left_comm] at he
  exact le_of_mul_le_mul_left he (by positivity)

theorem circular_bound {z : X L → ℂ} (hz : meanZero z) :
    dispersion (k L) * (∑ x, layer L 0 x * ‖z x‖^2) ≤
    ∑ i, ∑ x, link L 0 i x * jump z i x := by
  have he : ∑ x, z x = 0 := by
    have ht := mean_on (M := L) 0 hz
    simpa [chart,slot,Function.comp_def] using ht
  have hh := mul_le_mul_of_nonneg_left (Fiber.variance z he) (disp_nonneg (k L))
  rw [Finset.mul_sum] at hh
  have hb := hh.trans (Finset.sum_le_sum fun i _ => circular z i)
  have hx : ∀ x : X L, covers L 0 x := fun _ _ => ZMod.val_lt _
  simp only [link,hx,ite_true,full_layer,← Finset.mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end LSM.Pure
