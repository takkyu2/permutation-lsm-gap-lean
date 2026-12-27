module

public import Perm.Cuts

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Pure

open Function
variable {M L : ℕ} [NeZero L]

def allowed (M : ℕ) (a b : ZMod L) (j k : Fin L) :=
  if k = j then arc M a else arc M a ∩ arc M b

def pair (M : ℕ) (a b : ZMod L) (j : Fin L) (x : X L) : ℝ :=
  if near M a b then 0 else
    (∏ k, if x k ∈ allowed M a b j k then (1:ℝ) else 0) / (M:ℝ)^L

def tail (M L : ℕ) := (((2*M-L:ℕ):ℝ) / M)^(L-1)
def penalty (M : ℕ) (j : Fin L) (x : X L) := ∑ a, ∑ b, pair M a b j x

theorem pair_nn (M : ℕ) (a b : ZMod L) (j : Fin L) (x : X L) : 0 ≤ pair M a b j x := by
  unfold pair
  split
  · exact le_rfl
  · exact div_nonneg (Finset.prod_nonneg fun _ _ => by split <;> norm_num) (by positivity)

theorem penalty_nn (M : ℕ) (j : Fin L) (x : X L) : 0 ≤ penalty M j x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pair_nn _ _ _ _ _

set_option maxHeartbeats 600000 in
theorem penalty_ge (j : Fin L) (x : X L) {a b : ZMod L}
    (ha : covers M a x) (hb : covers M b (hop j x)) (hf : ¬near M a b) :
    1 / (M:ℝ)^L ≤ penalty M j x := by
  have he (k : Fin L) : x k ∈ allowed M a b j k := by
    have hk : x k ∈ arc M a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha k⟩
    unfold allowed
    split
    · exact hk
    · rename_i hn
      exact Finset.mem_inter.mpr ⟨hk,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by simpa [hop_apply,hn] using hb k⟩⟩
  have hp : pair M a b j x = 1 / (M:ℝ)^L := by simp [pair,hf,he]
  rw [← hp,penalty]
  exact (Finset.single_le_sum (f := fun c => pair M a c j x)
    (fun _ _ => pair_nn _ _ _ _ _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun c => ∑ d : ZMod L, pair M c d j x)
      (fun c _ => Finset.sum_nonneg fun d _ => pair_nn M c d j x) (Finset.mem_univ a))

theorem count_pair [NeZero M] (h : M ≤ L) (a b : ZMod L) (j : Fin L) :
    ∑ x, pair M a b j x ≤ tail M L := by
  by_cases hn : near M a b
  · simp only [pair,hn,ite_true,Finset.sum_const_zero,tail]
    positivity
  simp only [pair,hn,ite_false,← Finset.sum_div]
  rw [← Fintype.prod_sum (fun k t => if t ∈ allowed M a b j k then (1:ℝ) else 0)]
  have ht (k : Fin L) :
      (∑ t, if t ∈ allowed M a b j k then (1:ℝ) else 0) =
      if k=j then (M:ℝ) else (↑(2*M-L:ℕ):ℝ) := by
    rw [← Finset.sum_filter,show (Finset.univ.filter (· ∈ allowed M a b j k)) =
      allowed M a b j k by ext; simp,Finset.sum_const,nsmul_eq_mul,mul_one]
    unfold allowed
    split <;> simp [arc_size h,overlap h hn]
  simp_rw [ht]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),ite_eq_left (show j=j from rfl),
    Finset.prod_congr (s₂ := Finset.univ.erase j) (g := fun _ => (↑(2*M-L:ℕ):ℝ))
      rfl (fun _ h => ite_eq_right (Finset.mem_erase.mp h).1),Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,tail,div_pow]
  have hh : (M:ℝ)^L = (M:ℝ)^(L-1) * M := by
    rw [← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne L))]
  rw [hh,mul_div_mul_right _ _ (ppos M).ne']

theorem count_bound [NeZero M] (h : M ≤ L) (j : Fin L) :
    (∑ x, penalty M j x) ≤ (L:ℝ)^2 * tail M L := by
  unfold penalty
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := X L))]
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => count_pair h a b j).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  exact le_of_eq (by ring)

end LSM.Pure
