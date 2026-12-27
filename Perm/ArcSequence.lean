module

public import Perm.ArcCost

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Pure

open Function
variable {M L : ℕ} [NeZero L]

def δ (n : ℕ) := Real.exp (-(w n:ℝ)/2)

theorem length_ok (n : ℕ) : m n ≤ side n := Nat.sub_le _ _
theorem large (n : ℕ) : 1 < side n := by unfold side; omega
theorem delta_pos (n : ℕ) : 0 < δ n := Real.exp_pos _
theorem eta_pos (n : ℕ) : 0 < η n := Real.exp_pos _
theorem eta_le (n : ℕ) : η n ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ppos _).le)
theorem eta_sq (n : ℕ) : η n = δ n ^ 2 := by rw [η,δ,sq,← Real.exp_add,add_halves]

theorem side_top : Tendsto side atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ side n by unfold side;omega) tendsto_id

theorem w_top : Tendsto w atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [side_top.eventually_gt_atTop (b*b)] with n hn
  exact (Nat.le_sqrt.mpr (show b*b ≤ side n-1 by omega)).trans (Nat.le_succ _)

theorem rounding (n : ℕ) : (w n-1)^2 < side n ∧ side n ≤ (w n)^2 := by
  have hl := large n
  unfold w
  rw [Nat.add_sub_cancel,sq,sq]
  have h1 := Nat.le_sqrt.mp (le_refl (Nat.sqrt (side n - 1)))
  exact ⟨by omega,by have h2 := Nat.lt_succ_sqrt (side n-1); simp only [Nat.succ_eq_add_one] at h2; omega⟩

theorem widths (n : ℕ) :
    12 ≤ w n ∧ m n + w n = side n ∧ w n ≤ m n ∧ 3 * (w n)^2 ≤ 4 * m n := by
  have hs : 11 ≤ Nat.sqrt (side n-1) := Nat.le_sqrt.mpr (by unfold side; omega)
  have hw : 12 ≤ w n := Nat.succ_le_succ hs
  have hc := (rounding n).1
  have hv : (w n)^2 + 1 < side n + 2*w n := by
    rw [show w n = w n-1+1 by omega] at *
    simp only [Nat.add_sub_cancel] at *
    nlinarith
  have hk : 3 * (w n)^2 + 4 * w n ≤ 4 * side n := by nlinarith
  have hl : w n ≤ side n := by omega
  exact ⟨hw,Nat.sub_add_cancel hl,by unfold m;nlinarith [Nat.sub_add_cancel hl],
    by unfold m;omega⟩

instance positive_length (n : ℕ) : NeZero (m n) :=
  ⟨by have h := widths n;omega⟩

theorem tail_small (n : ℕ) : tail (m n) (side n) ≤ δ n := by
  obtain ⟨hw,hm,hl,_⟩ := widths n
  have hc : side n ≤ 2*m n := by omega
  have hm' : (m n:ℝ) + w n = side n := by exact_mod_cast hm
  have hh : (↑(2*m n-side n:ℕ):ℝ)/m n = -((w n:ℝ)/m n) + 1 := by
    rw [Nat.cast_sub hc,← hm']
    push_cast
    have hpos := ppos (m n)
    field_simp
    ring
  have hx := hh.le.trans (Real.add_one_le_exp _)
  refine le_trans (pow_le_pow_left₀ (by positivity) hx (side n-1)) ?_
  rw [← Real.exp_nat_mul,δ,Real.exp_le_exp,Nat.cast_sub (large n).le]
  have hm₀ := ppos (m n)
  have hw₀ : 1 ≤ (w n:ℝ) := by exact_mod_cast (show 1 ≤ w n by omega)
  rw [mul_neg,neg_div,neg_le_neg_iff,← mul_div_assoc]
  field_simp
  rw [Nat.cast_one]
  linarith only [hm',hm₀,hw₀]

theorem structure_bounded (n : ℕ) : structureFactor (state n) ≤ 3 := by
  refine (density_bound (length_ok n) (large n) (eta_pos n) (eta_le n)).trans ?_
  obtain ⟨_,hm,_,hc⟩ := widths n
  have hm' : (m n:ℝ) + w n = side n := by exact_mod_cast hm
  have hh : 3 * (w n:ℝ)^2 ≤ 4 * m n := by exact_mod_cast hc
  have hw : (side n:ℝ) ≤ (w n:ℝ)^2 := by exact_mod_cast (rounding n).2
  have hp := ppos (m n)
  rw [show (side n:ℝ)-m n = w n by linarith only [hm']]
  have hu := pow_le_pow_left₀ (by positivity) hh 2
  have hx := mul_le_mul_of_nonneg_right hw (sq_nonneg (w n:ℝ))
  field_simp
  nlinarith only [hu,hx,sq_nonneg (w n:ℝ),sq_nonneg (m n:ℝ)]

theorem size_bound (n : ℕ) :
    0 ≤ C n ∧ C n ≤ 2/(side n:ℝ) +
        2*side n*(2+(side n:ℝ)^2)*(2*(side n:ℝ)+1)^2 * δ n := by
  obtain ⟨h1,h2⟩ := curvature_estimate (length_ok n) (delta_pos n) (eta_pos n) (eta_le n)
    (eta_sq n) (0:Fin (side n))
  refine ⟨h1,h2.trans ?_⟩
  have ht := mul_le_mul_of_nonneg_left (tail_small n) (sq_nonneg (side n:ℝ))
  have hu := mul_le_mul_of_nonneg_left ht
    (show (0:ℝ) ≤ 2*side n*(2*(side n:ℝ)+1)^2 by positivity)
  linarith only [hu]

end LSM.Pure
