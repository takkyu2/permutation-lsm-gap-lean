module

public import Perm.Orders

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function

variable {a : ℝ} {u : Row}

theorem via_left (hu : flat u) (h : Site) (i : I) (s : G) :
    via u h (rot i * s) = via u 0 s := by
  unfold via
  rw [show u ∘ turn h (rot i * s) = u ∘ turn 0 s from
    funext (rotation_invariance hu _ _ _)]

theorem via_right (hu : flat u) (s : G) (i : I) :
    via u 0 (s * rot i) = via u 0 s := by
  have he : u ∘ turn 0 (rot i) = u := funext (hu _ _)
  have hh : (u ∘ turn 0 s) ∘ turn 0 (rot i) = u ∘ turn 0 (s * rot i) := by
    funext b; simp only [comp_apply,turn_twice,add_zero]
  unfold via
  rw [← dot_isometry u (u ∘ turn 0 s) (turn 0 (rot i)),he,hh]

theorem via_equiv (hu : flat u) {s t : G} (h : ∃ i j, s = rot i * (t * rot j)) :
    via u 0 s = via u 0 t := by
  obtain ⟨i,j,rfl⟩ := h
  rw [via_left hu,via_right hu]

theorem sum_via (h : central a u) : ∑ j, via u 0 (tr j) = a * sqMass u := by
  have he : ∑ j, u ∘ turn 0 (tr j) = a • u := by
    funext b
    rw [Finset.sum_apply,Pi.smul_apply,Complex.real_smul]
    exact central_left h b
  rw [show (∑ j, via u 0 (tr j)) = dot u (∑ j, u ∘ turn 0 (tr j)) from
    (dot_sum u (fun j => u ∘ turn 0 (tr j))).symm,he,dot_scale,dot_self]

theorem compressed (hu : flat u) (h : central a u) (ha : a ≠ 6) :
    sqMass (B u) = (4-2*a) * sqMass u := by
  have he (c : Site) (i : I) : via u c (rot i) = sqMass u := by
    rw [via,show u ∘ turn c (rot i) = u from funext (hu _ _),dot_self]
  have hf : via u 0 (tr 1) = (a+1)*sqMass u := by
    have hh : u ∘ turn 0 (tr 1) = (a+1) • u := by
      funext b
      rw [Pi.smul_apply,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_one]
      exact reflection hu h ha b
    rw [via,hh,dot_scale,dot_self]
  have h2 : via u 0 (tr 2) = via u 0 (tr 0) := via_equiv hu (by decide)
  have h3 : via u 0 (tr 3) = via u 0 (tr 0) := via_equiv hu (by decide)
  have h4 : via u 0 (tr 4) = via u 0 (tr 1) := via_equiv hu (by decide)
  have h5 : via u 0 (tr 5) = via u 0 (tr 0) := via_equiv hu (by decide)
  have ht := sum_via h
  rw [Fin.sum_univ_six,h2,h3,h4,h5,hf] at ht
  rw [route_energy,he,he,via_left hu,via_left hu,h3,h5]
  linarith only [ht]

theorem row_B {a : ℝ} (h : central a u) (ha : a = 0) :
    sqMass (B u) ≤ (28/5)*sqMass (part u) + 56*sqMass (rem u) := by
  subst a
  have ht := mix (B (part u)) (B (rem u))
  rw [← B_add,split_row,compressed (projected u) (central_part h) (by norm_num)] at ht
  linarith only [ht,B_bound (rem u)]

end LSM.BH
