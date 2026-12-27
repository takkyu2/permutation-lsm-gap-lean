module

public import Perm.Network

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM

variable {V A : Type} [Fintype V] [Fintype A]
variable (G : Net V A) (d : A → ℝ)

theorem connected_const {X : Type} {f : V → X}
    (h : ∀ e, f (G.v e) = f (G.u e)) (i j : V) : f i = f j := by
  induction G.connected i j with
  | rel i j h' => obtain ⟨e,rfl,rfl⟩ := h'; exact (h e).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

include G in
theorem net_nonempty : Nonempty V := by
  by_contra! hh
  have he := G.prob
  simp at he

@[simp] theorem mass_one : mass G 1 = 1 := by simp [mass, G.prob]
@[simp] theorem expect_one : expect G 1 = 1 := by simp [expect, ← Complex.ofReal_sum, G.prob]

theorem mass_nn (z : V → ℂ) : 0 ≤ mass G z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (G.mpos i).le (sq_nonneg _)

theorem mass_pos {z : V → ℂ} (hz : z ≠ 0) : 0 < mass G z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  exact Finset.sum_pos' (fun j _ => mul_nonneg (G.mpos j).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (G.mpos i) (pow_pos (norm_pos_iff.mpr hi) _)⟩

theorem form_nn (a : ℝ) (z : V → ℂ) : 0 ≤ form G d a z :=
  Finset.sum_nonneg fun e _ => mul_nonneg (G.wpos e).le (sq_nonneg _)

theorem band_trial (a : ℝ) (z : V → ℂ) :
    band G d a * mass G z ≤ form G d a z := by
  by_cases h : z = 0
  · subst z; simp [mass, form, diff]
  · exact (le_div_iff₀ (mass_pos G h)).mp
      (trial (P := fun _ => True) (W := mass G) (form_nn G d a) trivial (mass_pos G h))

@[simp] theorem form_zero (z : V → ℂ) : form G d 0 z = plain G z := by
  simp [form,plain,diff]

theorem plain_nn (z : V → ℂ) : 0 ≤ plain G z := by
  simpa using form_nn G (fun _ => 0) 0 z

theorem band_nn (a : ℝ) : 0 ≤ band G d a := by
  apply lower (P := fun _ => True) (W := mass G) (B := form G d a)
    ⟨1,trivial,by simp⟩
  intro z _ _
  simpa using form_nn G d a z

@[simp] theorem band_zero : band G d 0 = 0 := by
  refine le_antisymm ?_ (band_nn G d 0)
  simpa [plain] using band_trial G d 0 1

theorem form_kernel {z : V → ℂ} (hf : plain G z = 0) (i j : V) : z i = z j := by
  apply connected_const G (f := z) _ i j
  intro e
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun e _ => mul_nonneg (G.wpos e).le (sq_nonneg ‖z (G.v e) - z (G.u e)‖))).mp hf e
    (Finset.mem_univ _)
  simpa [(G.wpos e).ne', sub_eq_zero] using hh

theorem kernel_zero {z : V → ℂ} (hf : plain G z = 0) (hm : expect G z = 0) : z = 0 := by
  funext i
  have he : expect G z = z i := by
    unfold expect
    conv_lhs => enter [2,j]; rw [form_kernel G hf j i]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, G.prob, Complex.ofReal_one, one_mul]
  exact he.symm.trans hm

theorem lap_form (a : ℝ) (x y : V → ℂ) :
    ∑ i, conj (x i) * lap G d a y i =
    ∑ e, (G.w e : ℂ) * conj (diff G d a x e) * diff G d a y e := by
  simp only [lap, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro e _
  calc
    _ = ∑ i, ((if G.v e = i then (G.w e : ℂ) * conj (cis (a*d e)) * conj (x i) else 0) -
        (if G.u e = i then (G.w e : ℂ) * conj (x i) else 0)) * diff G d a y e := by
      apply Finset.sum_congr rfl
      intro i _
      unfold edge
      split_ifs <;> ring
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Fintype.sum_ite_eq, Fintype.sum_ite_eq]
      simp only [diff, map_sub, map_mul]
      ring

theorem conj_sq (c : ℂ) : conj c * c = (↑(‖c‖^2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.sq_norm]

theorem form_self (a : ℝ) (x : V → ℂ) :
    ∑ i, conj (x i) * lap G d a x i = (form G d a x : ℂ) := by
  rw [lap_form, form, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [mul_assoc, conj_sq, Complex.ofReal_mul]

theorem mass_self (x : V → ℂ) :
    ∑ i, conj (x i) * ((G.μ i : ℂ) * x i) = (mass G x : ℂ) := by
  rw [mass, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, conj_sq, Complex.ofReal_mul]

theorem diff_smul (a : ℝ) (z : V → ℂ) (c : ℂ) (e : A) :
    diff G d a (c • z) e = c * diff G d a z e := by
  simp only [diff, Pi.smul_apply, smul_eq_mul]
  ring

theorem form_smul (a : ℝ) (z : V → ℂ) (c : ℂ) :
    form G d a (c • z) = ‖c‖^2 * form G d a z := by
  simp only [form, diff_smul, norm_mul, mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mass_smul (z : V → ℂ) (c : ℂ) : mass G (c • z) = ‖c‖^2 * mass G z := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem expect_smul (z : V → ℂ) (c : ℂ) : expect G (c • z) = c * expect G z := by
  simp only [expect, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem expect_sub (x y : V → ℂ) : expect G (x-y) = expect G x - expect G y := by
  simp only [expect, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

end LSM
