module

public import Perm.ArcLimit

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Block

open Function LSM.Fiber Relation
variable {N M : ℕ} [NeZero M]

theorem any_density {t v ρ : ℝ} (ht : 0 < t) (hv : 0 < v) (hr : 0 < ρ)
    (n m : ℕ → ℕ) [∀ j, NeZero (n j)] [∀ j, NeZero (m j)]
    (hm : Tendsto m atTop atTop)
    (hρ : Tendsto (fun j => (n j:ℝ)/((m j:ℝ)+1)) atTop (𝓝 ρ)) :
    Tendsto (fun j => structureFactor (n j) (m j)) atTop (𝓝 1) ∧
    Tendsto (fun j => bend0 (m j) t v (0 : Fin (n j))) atTop (𝓝 0) ∧
    (∀ c < Real.pi^2*t, ∀ᶠ j in atTop,
      c < ((m j:ℝ)+1)^2 * gap0 (m j) t v (0 : Fin (n j))) ∧
    ∀ (B : ℝ) (ε : ℕ → ℝ), Tendsto (fun j => ((m j:ℝ)+1)^2 * ε j) atTop (𝓝 0) →
    ∀ᶠ j in atTop, B*(k (m j+1))^2 * bend0 (m j) t v (0 : Fin (n j))/2 + ε j <
      gap0 (m j) t v (0 : Fin (n j)) := by
  have hm' : Tendsto (fun j => (m j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hM : Tendsto (fun j => (m j:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hm'
  have hn : Tendsto (fun j => (n j:ℝ)) atTop atTop := by
    refine (hρ.pos_mul_atTop hr hM).congr fun j => ?_
    exact div_mul_cancel₀ _ (by positivity)
  have hb : ∀ᶠ j in atTop, 1 < m j ∧ 1 < n j := by
    filter_upwards [hm.eventually_gt_atTop 1,hn.eventually_gt_atTop 1] with j hj hk
    exact ⟨hj,by exact_mod_cast hk⟩
  have hs : Tendsto (fun j => structureFactor (n j) (m j)) atTop (𝓝 1) := by
    have hi := hm'.const_div_atTop 1
    have hh := (((hρ.mul (hi.const_add 1)).sub hi).mul hi).const_add 1
    simp only [add_zero,sub_zero,mul_zero] at hh
    refine hh.congr fun j => ?_
    rw [structure_exact]
    have h0 := Pure.ppos (m j)
    field_simp
  have ha : Tendsto (fun j => bend0 (m j) t v (0 : Fin (n j))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hn.const_div_atTop (2*t)) ?_ ?_
    · filter_upwards [hb] with j hj
      exact (block_bounds ht hv hj.2 hj.1 0).2.2.2.2.2.1
    · filter_upwards [hb] with j hj
      refine (block_bounds ht hv hj.2 hj.1 0).2.2.2.2.2.2.trans ?_
      have hp := Pure.ppos (m j)
      have hq := Pure.ppos (n j)
      field_simp
      linarith
  have hg (c : ℝ) (hc : c < Real.pi^2*t) : ∀ᶠ j in atTop,
      c < ((m j:ℝ)+1)^2 * gap0 (m j) t v (0 : Fin (n j)) := by
    have hh := (Pure.scaled_path m hm).mul_const t
    filter_upwards [hb,tendsto_const_nhds.eventually_lt hh hc] with j hj hu
    have h0 := Pure.ppos (m j)
    rw [mul_right_comm,mul_assoc] at hu
    exact hu.trans_le (mul_le_mul (by nlinarith) (block_bounds ht hv hj.2 hj.1 0).2.2.2.2.1
      (mul_nonneg ht.le (disp_nonneg _)) (sq_nonneg _))
  refine ⟨hs,ha,hg,?_⟩
  intro B ε hε
  have he := ((ha.const_mul (B*(2*Real.pi)^2)).div_const 2).add hε
  rw [mul_zero,zero_div,add_zero] at he
  have hp : 0 < Real.pi^2*t := by positivity
  filter_upwards [he.eventually_lt tendsto_const_nhds (half_pos hp),
    hg _ (half_lt_self hp)] with j h1 h2
  apply lt_of_mul_lt_mul_left _ (sq_nonneg ((m j:ℝ)+1))
  refine lt_of_eq_of_lt ?_ (lt_trans h1 h2)
  rw [k,Nat.cast_add,Nat.cast_one]
  field_simp

end LSM.Block
