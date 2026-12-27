module

public import Perm.Hops
public import Perm.Characters

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function

def index : I → I → Fin 6 :=
  ![![0,0,1,2],![0,0,3,4],![1,3,0,5],![2,4,5,0]]
def ren (s : G) (j : Fin 6) := index (s (pairs j).1) (s (pairs j).2)

set_option maxHeartbeats 1000000 in
theorem renamed : ∀ (s : G) j,
    (pairs (ren s j) = (s (pairs j).1, s (pairs j).2) ∨
      pairs (ren s j) = (s (pairs j).2, s (pairs j).1)) ∧
    tr (ren s j) * s = s * tr j := by decide

theorem ren_left (s : G) : LeftInverse (ren s⁻¹) (ren s) := by
  exact (show ∀ (t : G) j, ren t⁻¹ (ren t j) = j by decide) s

def onPairs (s : G) : Sym (Fin 6) :=
  ⟨ren s,ren s⁻¹,ren_left s,by simpa [RightInverse] using ren_left s⁻¹⟩

theorem hits_frame (h : Site) (s : G) (x : X) :
    hits (frame h s x) = hits x := by
  refine Fintype.sum_equiv (onPairs s) _ _ fun j => ?_
  change (if frame h s x (pairs j).1 = frame h s x (pairs j).2 then _ else _) =
    (if x (pairs (ren s j)).1 = x (pairs (ren s j)).2 then _ else _)
  rcases (renamed s j).1 with he|he <;>
    simp only [frame_val,add_right_inj,he,eq_comm]

theorem hits_label (s : G) (x : X) : hits (x ∘ s) = hits x :=
  (congrArg hits (frame_zero s x).symm).trans (hits_frame 0 s x)

def clear (x : X) := hits x = 0

theorem clear_iff (x : X) : clear x ↔ Injective x := by
  have hu : ∀ i j : I, i ≠ j →
      ∃ k, pairs k = (i,j) ∨ pairs k = (j,i) := by decide
  have hd : ∀ k, (pairs k).1 ≠ (pairs k).2 := by decide
  unfold clear hits
  constructor
  · intro h i j he
    by_contra hne
    obtain ⟨k,hk⟩ := hu i j hne
    have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h k (Finset.mem_univ _)
    rcases hk with hk|hk <;> simp [hk,he] at hv
  · intro h
    exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun he => hd j (h he))

def R (z : Vec) (x : X) : ℂ := if clear x then 0 else z x

theorem K_R (z : Vec) : K (R z) = R (K z) := by
  funext x
  simp only [K,R,clear,hits_label]
  split <;> simp [*]

theorem eig_R {a : ℝ} {z : Vec} (hz : eig a z) : eig a (R z) := by
  intro x
  rw [K_R,R,R,hz]
  split <;> simp

theorem R_add (u v : Vec) : R (u+v) = R u + R v := by
  funext x
  simp only [R,Pi.add_apply]
  split <;> simp

theorem R_self (u v : Vec) : dot u (R v) = dot (R u) v := by
  unfold dot
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold R
  split <;> simp

theorem RR (u : Vec) : R (R u) = R u := by
  funext x
  by_cases hc : clear x <;> simp [R,hc]

end LSM.BH
