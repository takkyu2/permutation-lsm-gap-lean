module

public import Perm.BlockForm
public import Perm.FullDressed

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Pure

open Function
variable {M L : ℕ} [NeZero L]

abbrev Part (L M : ℕ) := Fin L → ZMod M

def trans (L : ℕ) : Sym (X L) := Equiv.addRight 1

def slot (a : ZMod L) (r : ZMod M) : ZMod L := a + r.val
def chart (a : ZMod L) (z : Part L M) : X L := slot a ∘ z

omit [NeZero L] in
theorem hop_apply (i j : Fin L) (x : X L) :
    hop i x j = x j + if j=i then 1 else 0 := by
  simp [hop,Pi.single_apply]

omit [NeZero L] in
theorem slot_val (h : M ≤ L) [NeZero M] (a : ZMod L) (r : ZMod M) :
    (slot a r - a).val = r.val := by
  rw [slot,add_sub_cancel_left,ZMod.val_natCast_of_lt (lt_of_lt_of_le r.val_lt h)]

omit [NeZero L] in
theorem chart_inj (h : M ≤ L) [NeZero M] (a : ZMod L) :
    Function.Injective (chart (M := M) a) := by
  intro u v he
  funext i
  have hh := congrArg (fun y : X L => (y i-a).val) he
  simp only [chart,comp_apply,slot_val h] at hh
  exact ZMod.val_injective _ hh

theorem range_chart (h : M ≤ L) [NeZero M] (a : ZMod L) (x : X L) :
    covers M a x ↔ ∃ z : Part L M, chart a z = x := by
  constructor
  · intro hh
    refine ⟨fun i => ((x i-a).val:ZMod M),?_⟩
    funext i
    simp only [chart,comp_apply,slot,ZMod.val_natCast_of_lt (hh i),ZMod.natCast_zmod_val,
      add_sub_cancel]
  · rintro ⟨z,rfl⟩ i
    rw [chart,comp_apply,slot_val h]
    exact ZMod.val_lt _

theorem layer_sum (h : M ≤ L) [NeZero M] (a : ZMod L) (f : X L → ℝ) :
    (∑ x, layer M a x * f x) = (∑ z : Part L M, f (chart a z)) / (M:ℝ)^L := by
  simp only [layer,ite_mul,zero_mul,← Finset.sum_filter,one_div,inv_mul_eq_div,← Finset.sum_div]
  congr 1
  symm
  apply Finset.sum_bij (fun z _ => chart a z)
  · exact fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(range_chart h _ _).mpr ⟨z,rfl⟩⟩
  · exact fun _ _ _ _ he => chart_inj h a he
  · intro x hx
    obtain ⟨z,rfl⟩ := (range_chart h a _).mp (Finset.mem_filter.mp hx).2
    exact ⟨z,Finset.mem_univ _,rfl⟩
  · intros; rfl

theorem full_layer (x : X L) : layer L 0 x = 1/(L:ℝ)^L := by
  exact ite_eq_left (fun i => ZMod.val_lt _)

theorem layer_mass (h : M ≤ L) [NeZero M] (a : ZMod L) :
    ∑ x, layer M a x = 1 := by
  have he := layer_sum h a (fun _ => 1)
  simpa [Part,ZMod.card,div_self (show (M:ℝ)^L ≠ 0 by exact pow_ne_zero _ (by exact_mod_cast NeZero.ne M))] using he

variable {η : ℝ}

theorem expect (M : ℕ) (η : ℝ) (f : X L → ℝ) :
    (∑ x, prob M η x * f x) =
      (1-η)/L * (∑ a : ZMod L, ∑ x, layer M a x * f x) +
      η * ∑ x : X L, layer L 0 x * f x := by
  simp only [prob,add_mul,mul_assoc,Finset.sum_mul,Finset.sum_add_distrib,
    full_layer,← Finset.mul_sum]
  congr 1
  · congr 1;rw [Finset.sum_comm]
  · ring

theorem prob_mass (h : M ≤ L) [NeZero M] (η : ℝ) :
    ∑ x : X L, prob M η x = 1 := by
  have he := expect M η (fun _ : X L => 1)
  simp only [mul_one,layer_mass h,layer_mass le_rfl,Finset.sum_const,
    Finset.card_univ,ZMod.card,nsmul_eq_mul] at he
  rw [he]
  have hl : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  field_simp
  ring

end LSM.Pure
