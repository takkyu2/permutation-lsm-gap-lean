module

public import Perm.Position

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Seat

def factor (d n : ℕ) :=
  (1 + (d:ℝ) / count n)^2 * (Real.sinc (Real.pi / count n / 2))^2 / 4

theorem count_top : Tendsto (fun n => (count n : ℝ)) atTop atTop := by
  simpa [count] using tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop

theorem limit_factor (d : ℕ) : Tendsto (factor d) atTop (𝓝 (1/4)) := by
  have h := Real.continuous_sinc.continuousAt.tendsto.comp
    ((count_top.const_div_atTop Real.pi).div_const 2)
  unfold factor
  simpa [Function.comp_def] using
    ((((count_top.const_div_atTop d).const_add 1).pow 2).mul (h.pow 2)).div_const 4

theorem ratio_eq (d n : ℕ) {J v : ℝ} (hj : 0 ≤ J) (hv : 0 < v) :
    ratio d n J v = J / v * factor d n := by
  rw [ratio,delta,stiffness,exact_gap (N := count n) (by unfold count; omega) _ hj hv.le,
    exact_curvature _ _ hj hv.le, factor]
  have hn : (0:ℝ) < count n := by unfold count; positivity
  have ha : Real.pi / count n / 2 ≠ 0 := by positivity
  have he := Real.cos_two_mul_eq_one_sub (Real.pi / count n / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  rw [he,Real.sinc_of_ne_zero ha,k,periodSize,Nat.cast_add]
  have hp := Real.pi_pos
  field_simp
  push_cast
  ring

theorem ratio_limit (d : ℕ) {J v : ℝ} (hj : 0 ≤ J) (hv : 0 < v) :
    Tendsto (fun n => ratio d n J v) atTop (𝓝 (J / (4*v))) := by
  simp_rw [ratio_eq _ _ hj hv]
  convert (limit_factor d).const_mul (J/v) using 2
  ring

theorem scaled_limit (d : ℕ) {J v : ℝ} (hj : 0 ≤ J) (hv : 0 < v) (C : ℝ) :
    Tendsto (fun n => (periodSize d n : ℝ)^2 *
      (delta d n J v - C * (k (periodSize d n))^2 * stiffness d n J v / 2))
      atTop (𝓝 (Real.pi^2 * (J-4*C*v))) := by
  have ht (n : ℕ) : stiffness d n J v = 2*v := exact_curvature _ _ hj hv.le
  have he (n : ℕ) : (periodSize d n : ℝ)^2 *
      (delta d n J v - C * (k (periodSize d n))^2 * stiffness d n J v / 2) =
      (2 * Real.pi)^2 * v * (ratio d n J v - C) := by
    have hL : (0:ℝ) < periodSize d n := by unfold periodSize count; positivity
    have hp := Real.pi_pos
    rw [ratio,ht,k]
    field_simp
  simp_rw [he]
  convert ((ratio_limit d hj hv).sub_const C).const_mul ((2*Real.pi)^2*v) using 2
  field_simp
  ring

theorem no_constant (d : ℕ) (C : ℝ) :
    ∃ J : ℝ, 0 < J ∧ ∀ ε : ℕ → ℝ,
      Tendsto (fun n => (periodSize d n : ℝ)^2 * ε n) atTop (𝓝 0) →
      ∀ᶠ n in atTop, C * (k (periodSize d n))^2 * stiffness d n J 1 / 2 + ε n <
        delta d n J 1 := by
  let J := 4*|C| + 1
  have hj : 0 < J := by unfold J; positivity
  refine ⟨J,hj,?_⟩
  intro ε hε
  have h := scaled_limit d hj.le (show (0:ℝ) < 1 by norm_num) C
  have hh : 0 < Real.pi^2 * (J - 4*C*1) :=
    mul_pos (by positivity) (by unfold J; linarith [le_abs_self C])
  filter_upwards [hε.eventually_lt h hh] with n hn
  linarith [lt_of_mul_lt_mul_left hn (sq_nonneg _)]

end LSM.Seat
