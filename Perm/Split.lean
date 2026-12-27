module

public import Perm.Stable

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

variable {I : Type} [Fintype I] [DecidableEq I]

def move (g : Sym I) : Module.End ℂ (Wave I) where
  toFun := right g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem retract {U : Submodule ℂ (Wave I)} (hu : stable U) :
    ∃ (T : Module.End ℂ (Wave I)) (n : ℂ), n ≠ 0 ∧
      (∀ x, T x ∈ U) ∧ (∀ x ∈ U, T x = n • x) ∧
      ∀ (g : Sym I) x, T (right g x) = right g (T x) := by
  obtain ⟨B,hB⟩ := U.exists_isCompl
  let P := U.projection B hB
  let T : Module.End ℂ (Wave I) := ∑ g : Sym I, (move g⁻¹).comp (P.comp (move g))
  let n : ℂ := Fintype.card (Sym I)
  have hn : n ≠ 0 := by unfold n; exact_mod_cast Fintype.card_ne_zero
  have ht (x) : T x = ∑ g, right g⁻¹ (P (right g x)) := by
    simp only [T,LinearMap.sum_apply,LinearMap.comp_apply];rfl
  have hmem (x) : T x ∈ U := by
    rw [ht]
    exact U.sum_mem fun _ _ => hu _ _ (Submodule.projection_apply_mem hB _)
  have hid (x) (hx : x ∈ U) : T x = n • x := by
    have hx' (g : Sym I) : P (right g x) = right g x :=
      Submodule.projection_apply_left hB ⟨_,hu g x hx⟩
    simp only [ht,hx',right_twice,inv_mul_cancel,right_one,Finset.sum_const,
      Finset.card_univ,n,Nat.cast_smul_eq_nsmul]
  have hcomm (k : Sym I) (x) : T (right k x) = right k (T x) := by
    change T (right k x) = move k (T x)
    rw [ht,ht,map_sum]
    refine Fintype.sum_equiv (Equiv.mulRight k) _ _ ?_
    intro g
    change right g⁻¹ (P (right g (right k x))) = right k (right (g*k)⁻¹ (P (right (g*k) x)))
    rw [right_twice,right_twice,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]
  exact ⟨T,n,hn,hmem,hid,hcomm⟩

/-- Averaging a retraction gives the invariant complement inside W. -/
theorem exhaustive {U W : Submodule ℂ (Wave I)}
    (hu : stable U) (hw : stable W) (h : U ≤ W)
    (hd : ∀ R : Submodule ℂ (Wave I), R ≤ W → stable R → (∃ z ∈ R, z ≠ 0) →
      ∃ z ∈ R, z ≠ 0 ∧ z ∈ U) : W ≤ U := by
  obtain ⟨T,n,hn,hmem,hid,hcomm⟩ := retract hu
  let R := W ⊓ LinearMap.ker T
  have hr : stable R := by
    intro g x hx
    obtain ⟨hx,hy⟩ := (show x ∈ W ∧ T x = 0 from hx)
    refine ⟨hw g x hx,?_⟩
    change T (right g x) = 0
    rw [hcomm,hy]; rfl
  intro x hx
  by_contra he
  have hy : n • x - T x ∈ R := by
    refine ⟨W.sub_mem (W.smul_mem _ hx) (h (hmem _)),?_⟩
    change T _ = 0
    rw [map_sub,map_smul,hid _ (hmem _),sub_self]
  have hne : n • x - T x ≠ 0 := by
    intro hh
    have hv := U.smul_mem n⁻¹ (hmem x)
    rw [← sub_eq_zero.mp hh,inv_smul_smul₀ hn] at hv
    exact he hv
  obtain ⟨z,hz,h0,hz'⟩ := hd R inf_le_left hr ⟨_,hy,hne⟩
  have hk : T z = 0 := hz.2
  rw [hid _ hz'] at hk
  exact (smul_ne_zero hn h0) hk

end LSM.Ring
