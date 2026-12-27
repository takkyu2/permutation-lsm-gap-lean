module

public import Perm.Counting

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Pure

open Function
variable {M L : ℕ} [NeZero L]

variable {δ η : ℝ} [NeZero M]

def rare (M : ℕ) (δ η : ℝ) (x y : X L) :=
  δ/(L:ℝ)^L + δ * ((prob M η x + prob M η y) / 2)

omit [NeZero M] in
theorem rare_nn (M : ℕ) (hd : 0 < δ) (he : 0 < η) (hu : η ≤ 1) (x y : X L) :
    0 ≤ rare M δ η x y :=
  add_nonneg (by positivity) (mul_nonneg hd.le (div_nonneg
    (add_nonneg (prob_pos _ he hu _).le (prob_pos _ he hu _).le) (by norm_num)))

omit [NeZero M] in
theorem uncovered (M : ℕ) (hd : 0 < δ) (he : 0 < η) (hu : η ≤ 1) (hh : η = δ^2)
    {x : X L} (hx : ¬(∃ a, covers M a x)) (y : X L) :
    ψ M η x * ψ M η y ≤ rare M δ η x y := by
  push Not at hx
  have ht : (ψ M η x)^2 = δ * (δ/(L:ℝ)^L) := by
    rw [ψ_sq M he hu,prob]
    simp only [layer,hx,ite_false,Finset.sum_const_zero,mul_zero,zero_add,hh,← mul_div_assoc,sq]
  unfold rare
  rw [← ψ_sq M he hu,← ψ_sq M he hu]
  apply le_of_mul_le_mul_left _ hd
  have hb : 0 ≤ δ * (δ/(L:ℝ)^L) := by positivity
  nlinarith only [sq_nonneg (ψ M η x - δ * ψ M η y),ht,hb,
    sq_nonneg (δ * ψ M η x)]

theorem bad_cost (h : M ≤ L) (hd : 0 < δ) (he : 0 < η) (hu : η ≤ 1)
    (hh : η = δ^2) (i j : Fin L) (x : X L) :
    let p := ψ M η (L := L)
    let g := disp i (j,x) + correct M i (hop j x) - correct M i x
    g = 1/(L:ℝ) ∨ p x * p (hop j x) ≤ rare M δ η x (hop j x) + penalty M j x := by
  let p := ψ M η (L := L)
  have hs := le_add_of_nonneg_right (a := rare M δ η x (hop j x)) (penalty_nn M j x)
  by_cases ha : ∃ a, covers M a x
  · by_cases hb : ∃ b, covers M b (hop j x)
    · have hx := choice_ok ha
      have hy := choice_ok hb
      by_cases hc : near M (choice M x) (choice M (hop j x))
      · exact Or.inl (good_step i hx hy hc)
      right
      have hz := penalty_ge j x hx hy hc
      have h1 := (ψ_sq M he hu x).le.trans (prob_le h he hu x)
      have h2 := (ψ_sq M he hu (hop j x)).le.trans (prob_le h he hu (hop j x))
      apply le_trans _ (hz.trans (le_add_of_nonneg_left (rare_nn _ hd he hu _ _)))
      nlinarith only [h1,h2,sq_nonneg (p x - p (hop j x))]
    · right
      apply le_trans _ hs
      simpa only [rare,add_comm,mul_comm] using uncovered M hd he hu hh hb x
  · exact Or.inr ((uncovered M hd he hu hh ha _).trans hs)

def weighted (M : ℕ) (η : ℝ) (i j : Fin L) (x : X L) :=
  ψ M η x * ψ M η (hop j x) *
    (disp i (j,x) + correct M i (hop j x) - correct M i x)^2

theorem edge_bound (h : M ≤ L) (hd : 0 < δ) (he : 0 < η) (hu : η ≤ 1)
    (hh : η = δ^2) (i j : Fin L) (x : X L) :
    weighted M η i j x ≤
      (prob M η x + prob M η (hop j x)) / 2 * (1 / (L:ℝ))^2 +
      (rare M δ η x (hop j x) + penalty M j x) * (2*(L:ℝ)+1)^2 := by
  rw [weighted]
  have hr := add_nonneg (rare_nn M hd he hu x (hop j x)) (penalty_nn M j x)
  rcases bad_cost h hd he hu hh i j x with h1|h1
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hr (sq_nonneg _)))
    rw [h1]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← ψ_sq _ he hu,← ψ_sq _ he hu]
    nlinarith only [sq_nonneg (ψ M η x - ψ M η (hop j x))]
  · refine le_trans (mul_le_mul h1 (rough M i j x) (sq_nonneg _) hr) ?_
    exact le_add_of_nonneg_left (mul_nonneg (div_nonneg
      (add_nonneg (prob_pos _ he hu _).le (prob_pos _ he hu _).le) (by norm_num)) (sq_nonneg _))

end LSM.Pure
