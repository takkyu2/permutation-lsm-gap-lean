module

public import Perm.ArcSequence

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Pure

open Function
variable {M L : ℕ} [NeZero L]

theorem scaled_path (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => (n j:ℝ)^2 * dispersion (k (n j+n j))) atTop (𝓝 (Real.pi^2)) := by
  have ht : Tendsto (fun j => (n j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hv := Real.continuous_sinc.continuousAt.tendsto.comp ((ht.const_div_atTop Real.pi).div_const 2)
  have h : Tendsto (fun j => Real.pi^2 * (Real.sinc (Real.pi / n j / 2))^2) atTop (𝓝 (Real.pi^2)) := by
    simpa [comp_def] using (hv.pow 2).const_mul (Real.pi^2)
  refine h.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with j hj
  have he := Real.cos_two_mul_eq_one_sub (Real.pi / n j / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  rw [Real.sinc_of_ne_zero (by positivity : Real.pi / n j / 2 ≠ 0),dispersion,k,Nat.cast_add,
    ← two_mul,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),he]
  have hp := Real.pi_pos
  field_simp
  ring

theorem fast (r : ℕ) : Tendsto (fun n => (side n:ℝ)^r *
    (2*side n*(2+(side n:ℝ)^2)*(2*(side n:ℝ)+1)^2 * δ n)) atTop (𝓝 0) := by
  let l : Polynomial ℝ := (2 * Polynomial.X)^2
  let p := l^r * (2*l*(2+l^2)*(2*l+1)^2)
  have hw : Tendsto (fun n => (w n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp w_top
  have ht := p.tendsto_div_exp_atTop.comp (hw.atTop_div_const (show (0:ℝ) < 2 by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro n; have hp := delta_pos n; positivity
  intro n
  have hn : (side n:ℝ) ≤ (w n:ℝ)^2 := by exact_mod_cast (rounding n).2
  have hp := delta_pos n
  simp only [comp_apply,p,l,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [div_eq_mul_inv,← Real.exp_neg,← neg_div,δ]
  simp only [mul_assoc]
  gcongr

theorem curv_limit :
    Tendsto C atTop (𝓝 0) ∧
    ∀ c > (2:ℝ), ∀ᶠ n in atTop, (side n:ℝ)*C n < c := by
  have ht : Tendsto (fun n => (side n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp side_top
  constructor
  · have hh := (ht.const_div_atTop 2).add (fast 0)
    simp only [zero_add,pow_zero,one_mul] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun n => (size_bound n).1) (fun n => (size_bound n).2)
  · intro c hc
    have hh := (fast 1).const_add 2
    rw [add_zero] at hh
    filter_upwards [hh.eventually_lt tendsto_const_nhds hc] with n hn
    have hu := mul_le_mul_of_nonneg_left (size_bound n).2 (ppos (side n)).le
    rw [mul_add,mul_div_cancel₀ _ (ppos (side n)).ne'] at hu
    rw [pow_one] at hn
    exact lt_of_le_of_lt hu hn

theorem lower_limit (c : ℝ) (hc : c < Real.pi^2) :
    ∀ᶠ n in atTop, c < (side n:ℝ)^2 * Δ n := by
  filter_upwards [tendsto_const_nhds.eventually_lt (scaled_path side side_top) hc] with n hn
  exact hn.trans_le (mul_le_mul_of_nonneg_left
    (gap_bound (length_ok n) (eta_pos n) (eta_le n) (large n) 0) (sq_nonneg _))

theorem failure (B : ℝ) (ε : ℕ → ℝ)
    (hε : Tendsto (fun n => (side n:ℝ)^2 * ε n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, B * (k (side n))^2 * C n / 2 + ε n < Δ n := by
  have ht := ((curv_limit.1.const_mul (B*(2*Real.pi)^2)).div_const 2).add hε
  rw [mul_zero,zero_div,add_zero] at ht
  have hp : 0 < Real.pi^2 := by positivity
  filter_upwards [ht.eventually_lt tendsto_const_nhds (half_pos hp),
    lower_limit _ (half_lt_self hp)] with n h1 h2
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (side n:ℝ))
  have hl := ppos (side n)
  refine lt_of_eq_of_lt ?_ (lt_trans h1 h2)
  unfold k
  field_simp

end LSM.Pure
