module

public import Perm.Rayleigh

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Path

variable {N : ℕ} [NeZero N]

theorem sum_residues {M : Type} [AddCommMonoid M] (f : ZMod N → M) :
    ∑ r, f r = ∑ i ∈ Finset.range N, f (i : ZMod N) := by
  refine Finset.sum_bij' (fun i _ => i.val) (fun i _ => (i : ZMod N))
    (fun i _ => Finset.mem_range.mpr (ZMod.val_lt i)) (by simp)
    (fun i _ => ZMod.natCast_zmod_val i)
    (fun i hi => ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)) ?_
  intro i _
  rw [ZMod.natCast_zmod_val]

def line (z : ZMod N → ℂ) :=
  ∑ i ∈ Finset.range (N-1), ‖z ((i:ZMod N) + 1) - z i‖^2

def reflect (z : ZMod N → ℂ) (r : ZMod (N+N)) :=
  if r.val < N then z r.val else z ((N+N-1-r.val : ℕ) : ZMod N)

omit [NeZero N] in
theorem first_half (z : ZMod N → ℂ) {i : ℕ} (h : i < N) :
    reflect z (i : ZMod (N+N)) = z i := by
  rw [reflect,ZMod.val_natCast_of_lt (by omega),ite_eq_left_iff.mpr (by omega)]

omit [NeZero N] in
theorem second_half (z : ZMod N → ℂ) {i : ℕ} (h : i < N) :
    reflect z ((N+i:ℕ) : ZMod (N+N)) = z ((N-1-i : ℕ) : ZMod N) := by
  rw [reflect,ZMod.val_natCast_of_lt (by omega),ite_eq_right_iff.mpr
    (fun h' => (not_lt_of_ge (Nat.le_add_right _ _) h').elim),show N+N-1-(N+i) = N-1-i by omega]

theorem reflect_sum {M : Type} [AddCommMonoid M] (z : ZMod N → ℂ) (F : ℂ → M) :
    ∑ r, F (reflect z r) = (∑ i, F (z i)) + ∑ i, F (z i) := by
  rw [sum_residues,Finset.sum_range_add,sum_residues (fun i => F (z i))]
  congr 1
  · exact Finset.sum_congr rfl fun _ hi => congrArg F (first_half z (Finset.mem_range.mp hi))
  · rw [← Finset.sum_range_reflect (fun i => F (z i))]
    exact Finset.sum_congr rfl fun _ hi => congrArg F (second_half z (Finset.mem_range.mp hi))

theorem reflect_boundary (z : ZMod N → ℂ) :
    reflect z (N:ZMod (N+N)) = z ((N-1:ℕ) : ZMod N) := by
  simpa only [add_zero,tsub_zero] using second_half z (Nat.pos_of_ne_zero (NeZero.ne N))

theorem reflect_energy (z : ZMod N → ℂ) :
    Cyclic.cost 0 (reflect z) = line z + line z := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne N)
  let D := fun i : ℕ => ‖reflect z (↑i + 1) - reflect z i‖^2
  have hp : N-1+1 = N := by omega
  have h1 : ∑ i ∈ Finset.range N, D i = line z := by
    conv_lhs => arg 1; rw [← hp]
    rw [Finset.sum_range_succ]
    have he : D (N-1) = 0 := by
      unfold D
      rw [← Nat.cast_succ,Nat.succ_eq_add_one,hp,reflect_boundary,first_half z (by omega),sub_self,norm_zero]
      norm_num
    rw [he,add_zero,line]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    unfold D
    rw [← Nat.cast_succ,first_half z (by omega), first_half z (by omega),Nat.cast_succ]
  have h2 : ∑ i ∈ Finset.range N, D (N+i) = line z := by
    conv_lhs => arg 1; rw [← hp]
    rw [Finset.sum_range_succ]
    have he : D (N+(N-1)) = 0 := by
      unfold D
      rw [← Nat.cast_succ,Nat.succ_eq_add_one,show N+(N-1)+1 = N+N by omega,ZMod.natCast_self,
        second_half z (by omega),tsub_self]
      have hh : reflect z 0 = z 0 := by simpa using first_half z hn
      simp [hh]
    rw [he,add_zero,line,← Finset.sum_range_reflect (fun i => ‖z ((i:ZMod N) + 1) - z i‖^2)]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    unfold D
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,add_assoc N i 1,second_half z (by omega),second_half z (by omega),
      show N-1-(i+1) = N-1-1-i by omega,show N-1-i = N-1-1-i+1 by omega,Nat.cast_add,Nat.cast_one,
      norm_sub_rev]
  simp only [Cyclic.cost,cis_zero,one_mul]
  rw [sum_residues,Finset.sum_range_add]
  exact congrArg₂ (· + ·) h1 h2

theorem path_bound (z : ZMod N → ℂ) (hz : ∑ i, z i = 0) :
    dispersion (k (N+N)) * sqMass z ≤ line z := by
  have he : ∑ i, reflect z i = 0 := (reflect_sum z id).trans (by simp [hz])
  have ht := Cyclic.poincare (reflect z) he
  rw [reflect_energy,sqMass,reflect_sum z (fun a => ‖a‖^2)] at ht
  unfold sqMass
  linarith

def reverse (z : ZMod N → ℂ) (r : ZMod N) := z (-1-r)
def mode (N : ℕ) [NeZero N] (i : ZMod N) :=
  ZMod.stdAddChar (N := N+N) i.val + ZMod.stdAddChar (N := N+N) (-1 - (i.val:ZMod (N+N)))

theorem reverse_sum {M : Type} [AddCommMonoid M] (z : ZMod N → ℂ) (F : ℂ → M) :
    ∑ i, F (reverse z i) = ∑ i, F (z i) :=
  Equiv.sum_comp (Equiv.subLeft (-1 : ZMod N)) (fun r => F (z r))

theorem reverse_energy (z : ZMod N → ℂ) : Cyclic.cost 0 (reverse z) = Cyclic.cost 0 z := by
  simp only [Cyclic.cost,reverse,cis_zero,one_mul]
  apply Fintype.sum_equiv (Equiv.subLeft (-2 : ZMod N))
  intro i
  change ‖z (-1-(i+1)) - z (-1-i)‖^2 = ‖z (-2-i+1) - z (-2-i)‖^2
  rw [show -1-(i+1) = -2-i by ring,show -2-i+1 = -1-i by ring,norm_sub_rev]

theorem cycle_para (x y : ZMod N → ℂ) :
    Cyclic.cost 0 (x+y) + Cyclic.cost 0 (x-y) =
      2 * (Cyclic.cost 0 x + Cyclic.cost 0 y) := by
  simp only [Cyclic.cost,cis_zero,one_mul,Pi.add_apply,Pi.sub_apply,← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show x (i+1) + y (i+1) - (x i + y i) =
      (x (i+1) - x i) + (y (i+1) - y i) by ring,
    show x (i+1) - y (i+1) - (x i - y i) = (x (i+1) - x i) - (y (i+1) - y i) by ring,
    parallelogram_law_with_norm ℂ]

theorem mirrored (hn : 1 < N) :
    let z : ZMod N → ℂ := ZMod.stdAddChar
    ∑ i, (z + reverse z) i = 0 ∧
      Cyclic.cost 0 (z + reverse z) = dispersion (k N) * sqMass (z + reverse z) := by
  let z : ZMod N → ℂ := ZMod.stdAddChar
  have hx : ∑ i, z i = 0 := Cyclic.char_sum hn
  have hy : ∑ i, reverse z i = 0 := (reverse_sum z id).trans hx
  have hp : ∑ i, (z + reverse z) i = 0 := by simp [Finset.sum_add_distrib,hx,hy]
  have hm : ∑ i, (z - reverse z) i = 0 := by simp [Finset.sum_sub_distrib,hx,hy]
  have hw : sqMass (reverse z) = sqMass z := reverse_sum z (fun a => ‖a‖^2)
  have he : Cyclic.cost 0 z = dispersion (k N) * sqMass z := Cyclic.plane_wave _
  refine ⟨hp,le_antisymm ?_ (Cyclic.poincare _ hp)⟩
  have ht := cycle_para z (reverse z)
  rw [reverse_energy,he] at ht
  have hv := mass_add_sub z (reverse z)
  rw [hw] at hv
  linarith only [ht,congrArg (dispersion (k N) * ·) hv,Cyclic.poincare _ hm]

theorem extend_mode :
    reflect (mode N) = (ZMod.stdAddChar (N := N+N) : ZMod (N+N) → ℂ) +
      reverse (ZMod.stdAddChar (N := N+N)) := by
  funext r
  have hn := ZMod.val_lt r
  rw [reflect,Pi.add_apply,reverse]
  split_ifs with h
  · simp only [mode,ZMod.val_natCast_of_lt h,ZMod.natCast_zmod_val]
  · have hl : N+N-1-r.val < N := by omega
    have he : ((N+N-1-r.val:ℕ):ZMod (N+N)) = -1-r := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_one,
        ZMod.natCast_zmod_val,zero_sub]
    simp only [mode,ZMod.val_natCast_of_lt hl,he,sub_sub_cancel]
    rw [add_comm]

theorem path_mode (hn : 1 < N) :
    ∑ i, mode N i = 0 ∧ mode N ≠ 0 ∧
    line (mode N) = dispersion (k (N+N)) * sqMass (mode N) := by
  have hm := mirrored (show 1 < N+N by omega)
  dsimp only at hm
  rw [← extend_mode] at hm
  obtain ⟨hs,he⟩ := hm
  have hz := reflect_sum (mode N) id
  simp only [id_eq,hs] at hz
  rw [reflect_energy, sqMass,reflect_sum _ (fun v => ‖v‖^2)] at he
  refine ⟨?_,?_,by unfold sqMass; linarith only [he]⟩
  · linear_combination -hz / 2
  · intro h
    have ht := congrFun h 0
    simp [mode,AddChar.map_zero_eq_one] at ht
    have hk : ZMod.stdAddChar (-1 : ZMod (N+N)) = -1 := by linear_combination ht
    have hne : (2 : ZMod (N+N)) = 0 := by
      apply neg_eq_zero.mp
      apply ZMod.injective_stdAddChar
      rw [show -(2:ZMod (N+N)) = -1 + -1 by ring,AddChar.map_add_eq_mul,hk,
        neg_mul_neg,one_mul,AddChar.map_zero_eq_one]
    have hx := congrArg ZMod.val hne
    rw [show (2 : ZMod (N+N)) = ((2:ℕ):ZMod (N+N)) by simp,
      ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hx
    contradiction

end LSM.Path
