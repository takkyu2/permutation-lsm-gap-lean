module

public import Perm.Tensor
public import Perm.GraphProject

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Block

open Function LSM.Fiber Relation
variable {N M : ℕ} [NeZero M]

omit [NeZero M] in
theorem join {x y z : X N M} (h : linked x y) (h' : linked y z) : linked x z :=
  EqvGen.trans _ _ _ h h'

omit [NeZero M] in
theorem back {x y : X N M} (h : linked x y) : linked y x := EqvGen.symm _ _ h

omit [NeZero M] in
theorem stay (x : X N M) : linked x x := EqvGen.refl _

omit [NeZero M] in
theorem walk (e : A N M) : linked (start e) (stop e) :=
  EqvGen.rel _ _ ⟨e,rfl,rfl⟩

theorem move_one (h : ZMod (M+1)) (p : Conf N M) (i : Fin N) (j : ZMod M) :
    linked (h,update p i 0) (h,update p i j) := by
  suffices ∀ a : ℕ, a < M → linked (h,update p i 0) (h,update p i (a : ZMod M)) by
    simpa only [ZMod.natCast_zmod_val] using this j.val j.val_lt
  intro a
  induction a with
  | zero => intro _; rw [Nat.cast_zero]; exact stay _
  | succ a ih =>
    intro ha
    refine join (ih (by omega)) ?_
    have he := walk (N := N) (M := M)
      (.inl (i,⟨a,by omega⟩,h,update p i (a:ZMod M)))
    simpa only [start,stop,step_update,Equiv.swap_apply_left,Nat.cast_succ] using he

theorem fixed (h : ZMod (M+1)) (p q : Conf N M) : linked (h,p) (h,q) := by
  suffices ∀ S : Finset (Fin N), (∀ i ∉ S, p i = q i) → linked (h,p) (h,q) from
    this Finset.univ (by simp)
  intro S
  induction S using Finset.induction_on generalizing q with
  | empty =>
    intro hp
    rw [show p = q by funext i; exact hp i (by simp)]
    exact stay _
  | @insert i S hi ih =>
    intro hp
    refine join (ih (update q i (p i)) ?_) ?_
    · intro j hj
      by_cases he : j = i
      · subst j; simp
      rw [update_of_ne he]
      exact hp j (by simp [he,hj])
    · refine join (back (move_one h q i (p i))) ?_
      simpa only [update_eq_self] using move_one h q i (q i)

theorem connected (hm : 1 < M) (x y : X N M) : linked x y := by
  let _ : Fact (1 < M) := ⟨hm⟩
  have h (a : ZMod (M+1)) : linked ((0,0) : X N M) (a,0) := by
    suffices ∀ j : ℕ, linked ((0,0) : X N M) ((j:ZMod (M+1)),0) by
      simpa only [ZMod.natCast_zmod_val] using this a.val
    intro j
    induction j with
    | zero => simp only [Nat.cast_zero]; exact stay _
    | succ j ih =>
      refine join ih (join (fixed _ _ (fun _ => 1)) ?_)
      have he := walk (N := N) (M := M) (.inr (j,fun _ => 1))
      simp [start,stop,move,free] at he
      rw [Nat.cast_succ]
      exact he
  exact join (back (join (h x.1) (fixed _ _ x.2))) (join (h y.1) (fixed _ _ y.2))

theorem volume_pos (N M : ℕ) [NeZero M] : 0 < volume N M := by unfold volume; positivity

/-- A particle edge occurs from both endpoints with weight t/2. A blocked
move is a zero-displacement loop. M=L-1 counts sites outside the obstacle. -/
def graph (N : ℕ) (hm : 1 < M) {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    Net (X N M) (A N M) where
  u := start
  v := stop
  w e := rate t v e / volume N M
  μ _ := 1 / volume N M
  wpos e := div_pos (by cases e <;> simp only [rate] <;> positivity) (volume_pos N M)
  mpos _ := div_pos one_pos (volume_pos N M)
  prob := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div]
             exact mul_inv_cancel₀ (volume_pos N M).ne'
  connected := connected hm

end LSM.Block
