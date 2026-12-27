module

public import Perm.BlockDensity
public import Perm.Limits

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Block

open Function LSM.Fiber Relation
variable {N M : ℕ} [NeZero M]

variable {t v : ℝ} (ht : 0 < t) (hv : 0 < v)

def finiteGap (n : ℕ) := stGap
  (graph (size n) (M := m n) (by unfold m; omega) ht hv) (rel (size n) (m n)) 0
def finiteCurvature (n : ℕ) := curvature
  (graph (size n) (M := m n) (by unfold m; omega) ht hv) (disp 0)

theorem structure_limit :
    Tendsto (fun n => structureFactor (size n) (m n)) atTop (𝓝 1) := by
  have he (n : ℕ) : structureFactor (size n) (m n) = 1 + 1 / (m n:ℝ) := by
    have hn : (0:ℝ) < m n := by unfold m; positivity
    rw [structure_exact,size,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    field_simp
  simp_rw [he]
  simpa only [add_zero] using (Seat.count_top.const_div_atTop 1).const_add 1

include ht hv

theorem finite_limits : Tendsto (finiteCurvature ht hv) atTop (𝓝 0) ∧
    ∀ c < Real.pi^2 * t,
    ∀ᶠ n in atTop, c < (size n:ℝ)^2 * finiteGap ht hv n := by
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Seat.count_top.const_div_atTop (2*t)) ?_ ?_
    · intro n
      unfold finiteCurvature
      obtain ⟨f,_,_,he,_⟩ := LSM.metric_exact
        (graph (size n) (M := m n) (by unfold m; omega) ht hv) (disp 0)
      rw [he]
      exact mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun e _ => mul_nonneg
          ((graph (size n) (M := m n) (by unfold m; omega) ht hv).wpos e).le (sq_nonneg _))
    intro n
    refine (twist_upper ht hv (M := m n) (by unfold m; omega) (0:Fin (size n))).trans ?_
    change _ ≤ 2*t / (m n:ℝ)
    have hn : (0:ℝ) < m n := by unfold m; positivity
    rw [size,Nat.cast_add (m n) 1,Nat.cast_one]
    field_simp
    linarith
  · have h := Seat.scaled_limit 1 ht.le (show (0:ℝ) < 1 by norm_num) 0
    simp only [mul_zero,zero_mul,zero_div,sub_zero] at h
    intro c hc
    filter_upwards [tendsto_const_nhds.eventually_lt h hc] with n hn
    refine lt_of_lt_of_le hn ?_
    have hs : Seat.periodSize 1 n = size n := Nat.add_comm _ _
    rw [hs]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hm : 1 < m n := by unfold m; omega
    refine le_trans ?_ (lower_bound ht hv (N := size n) (by unfold size m; omega) hm 0)
    rw [Seat.delta,Seat.exact_gap hm _ ht.le (by norm_num),dispersion,k,
      Nat.cast_add (m n) (m n),← two_mul (m n:ℝ),
      mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact le_of_eq (by ring)

theorem failure (C : ℝ) (ε : ℕ → ℝ)
    (hε : Tendsto (fun n => (size n:ℝ)^2 * ε n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      C * (k (size n))^2 * finiteCurvature ht hv n / 2 + ε n < finiteGap ht hv n := by
  obtain ⟨hc,hg⟩ := finite_limits ht hv
  have ht' := ((hc.const_mul (C*(2*Real.pi)^2)).div_const 2).add hε
  rw [mul_zero,zero_div,add_zero] at ht'
  have hp : 0 < Real.pi^2*t := by positivity
  filter_upwards [ht'.eventually_lt tendsto_const_nhds (half_pos hp),
    hg _ (half_lt_self hp)] with n h1 h2
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (size n:ℝ))
  have hl : (0:ℝ) < size n := by unfold size m; positivity
  refine lt_of_eq_of_lt ?_ (lt_trans h1 h2)
  unfold k
  field_simp

end LSM.Block
