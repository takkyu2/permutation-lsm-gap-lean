module

public import Perm.Boards

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function

def turn (a : Site) (s : G) : Sym Board :=
  Equiv.prodCongr (Equiv.addRight a) (Equiv.mulLeft s)
def next := turn 1 (rot (-1))
def prev := turn (-1) (rot 1)

def one (d : D) : Option Board :=
  match d.1.val,d.2 with
  | 0,false => some (1,rot (-1))
  | 3,true => some (-1,rot 1)
  | _,_ => none

def two (d e : D) : Option Board :=
  match d.1.val,d.2,e.1.val,e.2 with
  | 0,true,0,false => some (0,1)
  | 0,true,1,false => some (0,tr 0)
  | 1,true,1,false => some (0,1)
  | 1,true,2,false => some (0,tr 3)
  | 1,false,0,true => some (0,tr 0)
  | 1,false,0,false => some (2,rot 2)
  | 1,false,1,true => some (0,1)
  | 1,false,1,false => some (2,rot 2 * tr 0)
  | 2,true,2,true => some (3,rot 2 * tr 5)
  | 2,true,2,false => some (0,1)
  | 2,true,3,true => some (3,rot 2)
  | 2,true,3,false => some (0,tr 5)
  | 2,false,1,true => some (0,tr 3)
  | 2,false,2,true => some (0,1)
  | 3,false,2,true => some (0,tr 5)
  | 3,false,3,true => some (0,1)
  | _,_,_,_ => none

local instance optDecide (o : Option Board) (P : Prop) (Q : Board → Prop)
    [Decidable P] [∀ a, Decidable (Q a)] : Decidable (o.elim P Q) :=
  match o with
  | none => (inferInstance : Decidable P)
  | some b => (inferInstance : Decidable (Q b))

theorem one_table : ∀ d, (one d).elim (hits (step d base) = 1)
    (fun y => step d base = code y) := by decide

set_option maxHeartbeats 1500000 in
theorem two_table : ∀ d e, (two d e).elim
    (hits (step d base) = 0 ∨ hits (step e (step d base)) ≠ 0)
    (fun y => hits (step d base) ≠ 0 ∧ step e (step d base) = code y) := by decide

def eval (u : Row) (b : Board) (o : Option Board) :=
  o.elim 0 (fun a => u (turn a.1 a.2 b))

theorem sample (u : Row) (b a : Board) :
    (write u ∘ frame b.1 b.2) (code a) = u (turn a.1 a.2 b) := by
  rw [comp_apply,frame_code,write_code];rfl

theorem one_term (u : Row) (b : Board) (d : D) :
    (write u ∘ frame b.1 b.2) (step d base) = eval u b (one d) := by
  have hh := one_table d
  cases he : one d with
  | none =>
    rw [he] at hh
    change hits _ = 1 at hh
    rw [comp_apply,write_off _ (by rw [clear,hits_frame,hh]; decide)]
    rfl
  | some a =>
    rw [he] at hh
    change step d base = code a at hh
    rw [hh,sample]; rfl

theorem two_term (u : Row) (b : Board) (d e : D) :
    (if clear (step d base) then 0 else
      (write u ∘ frame b.1 b.2) (step e (step d base))) = eval u b (two d e) := by
  have hh := two_table d e
  cases he : two d e with
  | none =>
    rw [he] at hh
    change clear _ ∨ ¬clear _ at hh
    split
    · rfl
    · next h =>
      rw [comp_apply,write_off _ (by rw [clear,hits_frame]; exact hh.resolve_left h)]
      rfl
  | some a =>
    rw [he] at hh
    change ¬ clear _ ∧ step e (step d base) = code a at hh
    rw [ite_eq_right hh.1,hh.2,sample]; rfl

theorem one_sum (u : Row) (b : Board) :
    (∑ d, eval u b (one d)) = u (next b) + u (prev b) := by
  simp only [Fintype.sum_prod_type,Fin.sum_univ_four,Fintype.sum_bool]
  change 0 + u (next b) + (0+0) + (0+0) + (u (prev b)+0) = _
  ring

def paths (u : Row) (b : Board) :=
    6*u b + 2*u (turn 0 (tr 0) b) + 2*u (turn 0 (tr 3) b) + 2*u (turn 0 (tr 5) b)
      + u (turn 2 (rot 2) b) + u (turn 2 (rot 2 * tr 0) b)
      + u (turn 3 (rot 2) b) + u (turn 3 (rot 2 * tr 5) b)

theorem two_sum (u : Row) (b : Board) :
    (∑ d, ∑ e, eval u b (two d e)) = paths u b := by
  have h : turn 0 1 b = b := by simp [turn]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_four,Fintype.sum_bool,eval,two,
    Fin.val_zero, Fin.val_one, show (2:I).val = 2 from rfl,show (3:I).val = 3 from rfl, Option.elim_none, Option.elim_some,
    paths,h]
  ring

end LSM.BH
