module

public import Perm.Limits

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Seat

theorem same_data (d : ℕ) {J J' v : ℕ → ℝ} (hj : ∀ n, 0 < J n) (hj' : ∀ n, 0 < J' n)
    (hv : ∀ n, 0 < v n) : data d J v = data d J' v := by
  funext n
  simp only [data,stiffness,exact_curvature _ _ (hj n).le (hv n).le,
    exact_curvature _ _ (hj' n).le (hv n).le]
  congr 1
  ext a
  all_goals first | rfl | simp [ground_band _ (hj n).le (hv n).le a.property.le,
    ground_band _ (hj' n).le (hv n).le a.property.le]

theorem no_fixed_test (d : ℕ) {C : ℝ} (hc : 0 < C) :
    ¬∃ P : Data d → Prop, ∀ J : ℝ, 0 < J →
      (P (data d (fun _ => J) (fun _ => 1)) ↔ upper d (fun _ => J) (fun _ => 1) C) := by
  rintro ⟨P,hP⟩
  obtain ⟨J,hj,hn⟩ := no_constant d C
  have h1 : (0:ℝ) < 1 := by norm_num
  have hp : P (data d (fun _ => C) (fun _ => 1)) := by
    apply (hP C hc).mpr
    refine ⟨fun _ => 0,by simp,?_⟩
    have he := scaled_limit d hc.le h1 C
    have hh := he.eventually_lt (tendsto_const_nhds (x := (0:ℝ)))
      (mul_neg_of_pos_of_neg (by positivity) (by linarith))
    filter_upwards [hh] with n ht
    simpa using sub_neg.mp (neg_of_mul_neg_right ht (sq_nonneg _)) |>.le
  rw [same_data d (J' := fun _ => J) (fun _ => hc) (fun _ => hj) (fun _ => h1)] at hp
  obtain ⟨ε,hε,he⟩ := (hP J hj).mp hp
  obtain ⟨n,h1',h2'⟩ := ((hn ε hε).and he).exists
  exact (not_le_of_gt h1') h2'

theorem slow_pos (n : ℕ) : 0 < slow n := by unfold slow count; positivity

theorem slow_limits (d : ℕ) :
    Tendsto (fun n => ratio d n 1 (slow n)) atTop atTop ∧
    Tendsto (fun n => ratio d n (slow n) (slow n)) atTop (𝓝 (1/4)) := by
  constructor
  · simp_rw [ratio_eq _ _ (by norm_num : (0:ℝ) ≤ 1) (slow_pos _),slow,one_div,inv_inv]
    exact count_top.atTop_mul_pos (by norm_num) (limit_factor d)
  · simp_rw [ratio_eq _ _ (slow_pos _).le (slow_pos _),div_self (slow_pos _).ne',one_mul]
    exact limit_factor d

theorem no_bounded_test (d : ℕ) :
    ¬∃ P : Data d → Prop, ∀ J : ℕ → ℝ, (∀ n, 0 < J n) →
      (P (data d J slow) ↔ eventuallyBounded d J slow) := by
  rintro ⟨P,hP⟩
  obtain ⟨hu,hl⟩ := slow_limits d
  have hp := (hP slow slow_pos).mpr
    ⟨1,(hl.eventually_lt tendsto_const_nhds (by norm_num : (1:ℝ)/4 < 1)).mono fun _ h => h.le⟩
  have h1 : ∀ _ : ℕ, (0:ℝ) < 1 := fun _ => by norm_num
  rw [same_data d (J' := fun _ => 1) slow_pos h1 slow_pos] at hp
  obtain ⟨C,hC⟩ := (hP (fun _ => 1) h1).mp hp
  obtain ⟨n,h,h'⟩ := ((hu.eventually_gt_atTop C).and hC).exists
  exact (not_le_of_gt h) h'

end LSM.Seat
