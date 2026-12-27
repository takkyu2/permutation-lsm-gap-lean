module

public import Perm.Flux

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Seat

variable {N L : ℕ} [NeZero N] [NeZero L]

theorem adjacent_const {M : Type} (f : P N → M)
    (h : ∀ n : ℕ, n < N-1 → ∀ p, f (Equiv.swap (n : ZMod N) (n+1) * p) = f p)
    (p : P N) : f p = f 1 := by
  have aux (i j : ℕ) (hij : i < j) (hj : j < N) (s : P N) :
      f (Equiv.swap (i : ZMod N) (j : ZMod N) * s) = f s := by
    induction j generalizing s with
    | zero => omega
    | succ j ih =>
      by_cases hi : i = j
      · subst i
        rw [Nat.cast_succ]
        exact h j (by omega) s
      have ht (k : ℕ) (hk : i < k) (hk' : k < N) : (i:ZMod N) ≠ (k:ZMod N) := by
        intro he
        have hh := congrArg ZMod.val he
        rw [ZMod.val_natCast_of_lt (by omega : i < N),ZMod.val_natCast_of_lt hk'] at hh
        omega
      rw [Equiv.swap_comm,← Equiv.swap_mul_swap_mul_swap (ht j (by omega) (by omega))
        (ht (j+1) hij hj),mul_assoc,mul_assoc, Nat.cast_succ,h j (by omega),
        ih (by omega) (by omega),h j (by omega)]
  have hx {i j : ZMod N} (hij : i.val < j.val) (s : P N) : f (Equiv.swap i j * s) = f s := by
    simpa only [ZMod.natCast_zmod_val] using aux i.val j.val hij j.val_lt s
  refine p.swap_induction_on rfl ?_
  intro s i j hij ih
  rcases lt_trichotomy i.val j.val with h1|h1|h1
  · exact (hx h1 s).trans ih
  · exact (hij (ZMod.val_injective N h1)).elim
  · rw [Equiv.swap_comm,hx h1,ih]

theorem exchange_zero (i : ZMod N) (a : ℝ) (x : Vec N L) (he : exchange i a x = 0)
    (h : ZMod L) (p : P N) :
    cis (a * r i (h,p)) * x (h,p) = cis (a * r i (h,1)) * x (h,1) := by
  refine adjacent_const (fun q => cis (a * r i (h,q)) * x (h,q)) ?_ p
  intro n hn q
  rw [exchange,div_eq_zero_iff] at he
  have he' := he.resolve_right (by norm_num)
  have hu := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp he' n (Finset.mem_range.mpr hn)
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp hu (h,q) (Finset.mem_univ _)
  have ht := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))
  change cis (a * r i (slide n (h,q))) * x (slide n (h,q)) = _
  rw [← ht,← mul_assoc,← cis_add,show a * r i (h,q) + a * (r i (slide n (h,q)) - r i (h,q))
    = a * r i (slide n (h,q)) by ring]

theorem rotation_min {a : ℝ} (ha : |a| < k L / 2) (x : Vec N L)
    (he : rotation a x = dispersion a * sqMass x) (h : ZMod L) (p : P N) :
    x (h,p) = x (0,p) := by
  let y := fun q j => x (j,q)
  have ht : ∑ q, (Cyclic.cost a (y q) - dispersion a * sqMass (y q)) = 0 := by
    rw [rotation,sqMass,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm,
      Finset.sum_comm (s := Finset.univ (α := ZMod L))] at he
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,sub_eq_zero]
    exact he
  have hq := (Finset.sum_eq_zero_iff_of_nonneg
    (fun q _ => sub_nonneg.mpr (Cyclic.flux_bound a ha.le (y q)))).mp ht p (Finset.mem_univ _)
  exact Cyclic.flux_unique ha (y p) (sub_eq_zero.mp hq) h

theorem unique_ground {J v a : ℝ} (i : ZMod N) (hj : 0 < J) (hv : 0 < v)
    (ha : |a| < k L / 2) (x : Vec N L) (he : H i J v a x = E L i J v a * sqMass x) :
    ∃ c : ℂ, x = c • Ω L i a := by
  rw [ground_band i hj.le hv.le ha.le,H] at he
  have ht := mul_le_mul_of_nonneg_left (rotation_bound ha.le x) hv.le
  have hx : exchange i a x = 0 :=
    le_antisymm (le_of_mul_le_mul_left (by linarith) hj) (exchange_nn i a x)
  have hr : rotation a x = dispersion a * sqMass x := mul_left_cancel₀ hv.ne' (by rw [hx] at he; linarith)
  refine ⟨cis (a*r i ((0,1) : Space N L)) * x (0,1),?_⟩
  funext ⟨h,p⟩
  rw [Pi.smul_apply,smul_eq_mul,Ω,rotation_min ha x hr h p,
    ← exchange_zero i a x hx 0 p,show r i (h,p) = r i ((0,p) : Space N L) from rfl,
    mul_neg,mul_right_comm,cis_cancel,one_mul]

end LSM.Seat
