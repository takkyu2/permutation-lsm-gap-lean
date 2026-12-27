module

public import Perm.ArcDensity

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Pure

open Function
variable {M L : ℕ} [NeZero L]

def link (M : ℕ) (a : ZMod L) (i : Fin L) (x : X L) :=
  if covers M a (hop i x) then layer M a x else 0
def jump (z : X L → ℂ) (i : Fin L) (x : X L) := ‖z (hop i x) - z x‖^2

variable [NeZero M]

omit [NeZero L] in
theorem mean_on (a : ZMod L) {z : X L → ℂ} (hz : meanZero z) :
    ∑ y : Part L M, z (chart a y) = 0 := by
  let R : Sym (Fin L) → Sym (Part L M) := fun s => s.arrowCongr (Equiv.refl _)
  have he (s : Sym (Fin L)) : ∑ y : Part L M, z (rel L s (chart a y)) = ∑ y : Part L M, z (chart a y) :=
    Equiv.sum_comp (R s) (fun y => z (chart a y))
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl fun y : Part L M => fun _ => hz (chart a y)
  rw [Finset.sum_comm] at ht
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

theorem link_sum (h : M ≤ L) (a : ZMod L) (i : Fin L) (z : X L → ℂ) :
    ∑ x, link M a i x * jump z i x = (∑ y : Part L M,
      if covers M a (hop i (chart a y)) then jump z i (chart a y) else 0) / (M:ℝ)^L := by
  simpa only [link,ite_mul,mul_ite,mul_zero,zero_mul] using
    layer_sum h a (fun x => if covers M a (hop i x) then jump z i x else 0)

omit [NeZero L] [NeZero M] in
theorem chart_step (a : ZMod L) (i : Fin L) (p : Part L M) (b : ℕ) (hb : b < M-1) :
    hop i (chart a (update p i (b:ZMod M))) = chart a (update p i ((b:ZMod M)+1)) := by
  funext j
  rw [hop_apply]
  by_cases he : j=i
  · subst j
    simp only [chart,slot,update_self,comp_apply,ite_true]
    rw [← Nat.cast_succ,ZMod.val_natCast_of_lt (show b+1 < M by omega),
      ZMod.val_natCast_of_lt (show b < M by omega),Nat.cast_succ,add_assoc]
  · simp [he,chart]

theorem spring_term (h : M ≤ L) (a : ZMod L) (i : Fin L) (z : X L → ℂ) :
    Fiber.spring (z ∘ chart (M := M) a) i ≤
    2 * ((M:ℝ)^L * ∑ x, link M a i x * jump z i x) := by
  let F : Part L M → ℝ := fun y =>
    if covers M a (hop i (chart a y)) then jump z i (chart a y) else 0
  let u : Part L M → ℂ := z ∘ chart a
  have ht (p : Part L M) :
      Path.line (fun r => u (update p i r)) ≤ ∑ r, F (update p i r) := by
    rw [Path.line,Path.sum_residues]
    refine le_trans (b := ∑ b ∈ Finset.range (M-1), F (update p i (b:ZMod M))) ?_
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le M 1))
        (fun b _ _ => by unfold F jump; split <;> positivity))
    apply Finset.sum_le_sum
    intro b hb
    have hh := chart_step a i p b (Finset.mem_range.mp hb)
    have hm : covers M a (hop i (chart a (update p i (b:ZMod M)))) := by
      rw [hh]
      exact (range_chart h a _).mpr ⟨_,rfl⟩
    unfold F
    rw [ite_eq_left hm,jump,hh]
    exact le_rfl
  have hu := Finset.sum_le_sum (s := Finset.univ) fun p _ => ht p
  rw [Fiber.sum_update,ZMod.card,nsmul_eq_mul] at hu
  apply le_of_mul_le_mul_left _ (ppos M)
  rw [Fiber.spring_eq,link_sum h,mul_div_cancel₀ _ (pow_ne_zero _ (ppos M).ne')]
  change 2 * (∑ p, Path.line (fun r => u (update p i r))) ≤ (M:ℝ) * (2 * ∑ y,F y)
  linarith only [hu]

theorem layer_bound (h : M ≤ L) (a : ZMod L) {z : X L → ℂ} (hz : meanZero z) :
    dispersion (k (M+M)) * (∑ x, layer M a x * ‖z x‖^2) ≤
    ∑ i, ∑ x, link M a i x * jump z i x := by
  have ht := Fiber.tensor (M := M) (z ∘ chart a) (mean_on a hz)
  have hu := ht.trans (Finset.sum_le_sum fun i _ => spring_term h a i z)
  rw [← Finset.mul_sum,← Finset.mul_sum] at hu
  rw [layer_sum h a (fun x => ‖z x‖^2),← mul_div_assoc,div_le_iff₀ (pow_pos (ppos M) _)]
  simp only [sqMass,comp_apply] at hu
  linarith only [hu]

theorem arc_order (h : M ≤ L) : dispersion (k (L+L)) ≤ dispersion (k (M+M)) := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne M))
  have hp := Real.pi_pos
  have hx : k (M+M) ≤ Real.pi := by
    rw [k,div_le_iff₀ (by have := ppos M;push_cast;positivity)]
    push_cast
    nlinarith
  have he : k (L+L) ≤ k (M+M) := by
    unfold k
    exact div_le_div_of_nonneg_left (by positivity) (by have := ppos M; push_cast; positivity)
      (by exact_mod_cast Nat.add_le_add h h)
  have hz : 0 ≤ k (L+L) := (Cyclic.k_pos _).le
  exact Cyclic.sector_bound hz he (by linarith)

end LSM.Pure
