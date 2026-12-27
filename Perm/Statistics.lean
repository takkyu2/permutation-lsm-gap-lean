module

public import Perm.Unique

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Seat

variable {N L : ℕ} [NeZero N] [NeZero L]

theorem first_two (n : ℕ) :
    (∑ j ∈ Finset.range n, (j : ℝ)) = (n : ℝ) * (n-1) / 2 ∧
    (∑ j ∈ Finset.range n, (j : ℝ)^2) = (n : ℝ) * (n-1) * (2*n-1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih.1,ih.2]
    push_cast
    constructor <;> ring

theorem centered (N : ℕ) [NeZero N] :
    (∑ j : ZMod N, ((j.val:ℝ) - center N)) = 0 ∧
    (∑ j : ZMod N, ((j.val:ℝ) - center N)^2) = N * ((N:ℝ)^2 - 1) / 12 := by
  have he (f : ℝ → ℝ) :
      (∑ j : ZMod N, f j.val) = ∑ j ∈ Finset.range N, f j := by
    rw [Path.sum_residues]
    exact Finset.sum_congr rfl fun j hj => by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]
  rw [he (fun j => j - center N),he (fun j => (j - center N)^2)]
  simp only [sub_sq,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum,(first_two N).1,
    (first_two N).2,center]
  constructor <;> ring

omit [NeZero N] in
theorem tangent_at (L : ℕ) [NeZero L] (i : ZMod N) :
    HasDerivAt (Ω L i) (tangent L i) 0 :=
  hasDerivAt_pi.mpr fun z => cis_deriv (-r i z)

theorem parallel_tangent (L : ℕ) [NeZero L] (i : ZMod N) :
    ∑ z, conj (Ω L i 0 z) * deriv (Ω L i) 0 z = 0 := by
  have hh (h : ZMod L) : ∑ p, r i (h,p) = 0 :=
    (seat_sum i (fun j => (j.val:ℝ) - center N)).trans (by rw [(centered N).1,mul_zero])
  rw [(tangent_at L i).deriv,Fintype.sum_prod_type]
  simp only [Ω,tangent,zero_mul,cis_zero,map_one,one_mul,Complex.ofReal_neg,
    ← Finset.sum_mul,Finset.sum_neg_distrib,← Complex.ofReal_sum,hh,Complex.ofReal_zero,neg_zero,
    zero_mul,Finset.sum_const_zero]

theorem metric_exact (L : ℕ) [NeZero L] (i : ZMod N) :
    metricAA L i = ((N:ℝ)^2-1)/12 := by
  have hh (h : ZMod L) : ∑ p, (r i (h,p))^2 =
      (Fintype.card (P N):ℝ) * (((N:ℝ)^2 - 1)/12) := by
    refine (seat_sum i (fun j => ((j.val:ℝ) - center N)^2)).trans ?_
    rw [(centered N).2,mult]
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp
  rw [metricAA,(tangent_at L i).deriv,sqMass,Fintype.sum_prod_type]
  simp only [tangent,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,norm_neg,
    Real.norm_eq_abs,sq_abs,hh,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Space,Fintype.card_prod,Nat.cast_mul]
  rw [div_eq_iff (by positivity)]
  ring

theorem uniform_mass (L : ℕ) [NeZero L] (i : ZMod N) (a : ℝ) :
    sqMass (Ω L i a) / Fintype.card (Space N L) = 1 := by
  simp [sqMass,omega_unit,NeZero.ne L]

end LSM.Seat
