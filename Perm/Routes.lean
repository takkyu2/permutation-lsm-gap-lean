module

public import Perm.Itinerary

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function

def B (u : Row) := R (adj (write u))

theorem one_step (u : Row) (b : Board) : read (adj (write u)) b = u (next b) + u (prev b) := by
  rw [read,comp_apply,code,adj_cov]
  simp only [adj,one_term u b,one_sum]

theorem B_frame (u : Row) (b : Board) :
    B u ∘ frame b.1 b.2 = R (adj (write u ∘ frame b.1 b.2)) := by
  funext x
  rw [comp_apply,B,R,clear,hits_frame,adj_cov]
  rfl

theorem two_step (u : Row) (b : Board) : read (adj (B u)) b = paths u b := by
  rw [read,comp_apply,code,adj_cov,B_frame,← two_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [← two_term]
  rw [R]
  split <;> simp [*,adj]

theorem B_add (u v : Row) : B (u+v) = B u + B v := by
  rw [B,write_add,adj_add,R_add]; rfl

theorem B_sq (u : Row) : sqMass (B u) = dot u (paths u) := by
  rw [← dot_self]
  conv_lhs =>
    lhs; rw [B]
  rw [← R_self,show R (B u) = B u from RR _,← adj_symm,dot_write,
    show read (adj (B u)) = paths u from funext (two_step u)]

def via (u : Row) (a : Site) (s : G) := dot u (u ∘ turn a s)

theorem route_energy (u : Row) : sqMass (B u) =
    6*sqMass u + 2*via u 0 (tr 0) + 2*via u 0 (tr 3) + 2*via u 0 (tr 5)
      + via u 2 (rot 2) + via u 2 (rot 2 * tr 0)
      + via u 3 (rot 2) + via u 3 (rot 2 * tr 5) := by
  have he : paths u = (6:ℝ) • u + (2:ℝ) • (u ∘ turn 0 (tr 0)) +
      (2:ℝ) • (u ∘ turn 0 (tr 3)) + (2:ℝ) • (u ∘ turn 0 (tr 5)) + (u ∘ turn 2 (rot 2)) +
      (u ∘ turn 2 (rot 2 * tr 0)) + (u ∘ turn 3 (rot 2)) + (u ∘ turn 3 (rot 2 * tr 5)) := by
    funext b
    simp [paths,Complex.real_smul]
  rw [B_sq,he]
  simp only [dot_add,dot_scale,dot_self,via]

theorem B_bound (u : Row) : sqMass (B u) ≤ 16 * sqMass u := by
  have he (a : Site) (s : G) : via u a s ≤ sqMass u := by
    have hh := dot_bound u (u ∘ turn a s)
    rw [norm_isometry] at hh
    unfold via
    linarith
  rw [route_energy]
  linarith only [he 0 (tr 0),he 0 (tr 3),he 0 (tr 5),he 2 (rot 2),he 2 (rot 2 * tr 0),
    he 3 (rot 2),he 3 (rot 2 * tr 5)]

theorem step_count (b : Board) (d : D) : hits (step d (code b)) ≤ 1 := by
  let d' := (b.2 d.1,d.2)
  have he : step d (code b) = frame b.1 b.2 (step d' base) := by
    funext j
    simp only [code,d',step,update_apply,frame_val,b.2.apply_eq_iff_eq,add_assoc]
    split_ifs <;> simp [*]
  rw [he,hits_frame]
  have hh := one_table d'
  cases hu : one d' with
  | none =>
    rw [hu] at hh
    exact le_of_eq hh
  | some a =>
    rw [hu] at hh
    change step d' base = code a at hh
    rw [hh,show hits (code a) = 0 from code_clear a]
    decide

theorem B_off (u : Row) (x : X) (h : hits x ≠ 1) : B u x = 0 := by
  rw [B,R]
  split
  · rfl
  · next hc =>
    refine Finset.sum_eq_zero fun d _ => write_off _ ?_
    intro hh
    obtain ⟨b,hb⟩ := rep hh
    have ht := step_count b (rev d)
    rw [hb,step_rev] at ht
    unfold clear at hc
    omega

theorem B_interaction (u : Row) : interaction (B u) = sqMass (B u) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : hits x = 1
  · rw [h,Nat.cast_one,one_mul]
  · simp [B_off u x h]

end LSM.BH
