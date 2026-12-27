module

public import Perm.Pair

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

variable {I : Type} [Fintype I] [DecidableEq I]

variable {z : Wave I} {S : Finset I}

theorem lap_energy {a : ℝ} (h : spectrum a z) : exchanges z = a * sqMass z := by
  have ht (i j : I) : bond z i j = ∑ p,
      ((z p - right (Equiv.swap i j) z p) * conj (z p)).re := by
    rw [bond_formula]
    simp only [sub_mul,Complex.sub_re,Finset.sum_sub_distrib,← Complex.re_sum,Complex.mul_conj,
      Complex.ofReal_re,sqMass,Complex.sq_norm]
  rw [exchanges]
  simp only [ht]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := I)) (t := Finset.univ (α := Sym I))]
  simp only [← Complex.re_sum,← Finset.sum_mul]
  change (∑ p, lap z p * conj (z p)).re / 2 = _
  unfold spectrum at h
  rw [Complex.re_sum]
  have he (p : Sym I) : (lap z p * conj (z p)).re = 2 * a * ‖z p‖^2 := by
    rw [h,mul_assoc,mul_assoc,Complex.mul_conj,Complex.sq_norm,← Complex.ofReal_mul,
      ← Complex.ofReal_ofNat,← Complex.ofReal_mul,Complex.ofReal_re,mul_assoc]
  simp only [he,← Finset.mul_sum,sqMass]
  ring

theorem spectrum_uses (hu : uses S z) (hh : harmonic S z) (hi : inside S z = 0) :
    spectrum (S.card * ((Fintype.card I:ℝ) - S.card + 1)) z := by
  intro p
  let f := fun i j => z p - right (Equiv.swap i j) z p
  let B := fun (U W : Finset I) => ∑ i ∈ U, ∑ j ∈ W, f i j
  have h0 : B S S = 0 := Finset.sum_eq_zero fun i hx =>
    Finset.sum_eq_zero fun j hy => by simp only [f,inside_zero hi hx hy,sub_self]
  have h1 : B Sᶜ Sᶜ = 0 := Finset.sum_eq_zero fun i hx =>
    Finset.sum_eq_zero fun j hy => by
      simp only [f,(bond_zero_iff _ _ _).mp (outside_zero hu hx hy),sub_self]
  have hr (i : I) (hx : i ∈ S) :
      ∑ j ∈ Sᶜ, f i j = ((Fintype.card I:ℂ) - S.card + 1) * z p := by
    have hw := congrFun (hh i hx) p
    have he : right (Equiv.swap i i) z p = z p := congrFun ((bond_zero_iff _ _ _).mp (bond_self z i)) p
    rw [eraseSum,erase_set,Finset.sum_insert (by simpa using hx),Pi.add_apply,he,
      Finset.sum_apply,Pi.zero_apply] at hw
    simp only [f,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_compl,
      eq_neg_of_add_eq_zero_right hw,Nat.cast_sub (Finset.card_le_univ S)]
    ring
  have h2 : B S Sᶜ = (S.card:ℂ) * ((Fintype.card I:ℂ) - S.card + 1) * z p := by
    rw [show B S Sᶜ = _ from Finset.sum_eq_card_nsmul hr,nsmul_eq_mul,mul_assoc]
  have h3 : B Sᶜ S = B S Sᶜ := by
    unfold B
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      unfold f; rw [Equiv.swap_comm]
  have ht : lap z p = B S S + B S Sᶜ + (B Sᶜ S + B Sᶜ Sᶜ) := by
    simp only [lap,B,f,← Finset.sum_add_distrib,Finset.sum_add_sum_compl]
  rw [ht,h1,h0,h3,h2]
  push_cast
  ring

theorem span_spectrum {a : ℝ} {P : Wave I → Prop}
    (h : ∀ v, P v → spectrum a v) (hz : z ∈ sector P) : spectrum a z := by
  induction hz using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => intro p; simp [lap,right]
  | add v w _ _ hv hw =>
    intro p
    have he : lap (v+w) p = lap v p + lap w p := by
      simp only [lap,Pi.add_apply,right,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [he,hv,hw,Pi.add_apply,mul_add]
  | smul a v _ hv =>
    intro p
    have he : lap (a • v) p = a * lap v p := by
      simp only [lap,Pi.smul_apply,right,smul_eq_mul,Finset.mul_sum,mul_sub]
    rw [he,hv,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem st_span (hz : z ∈ sector ST) : exchanges z = Fintype.card I * sqMass z := by
  apply lap_energy
  apply span_spectrum _ hz
  rintro v ⟨hn,i,hu⟩
  simpa using spectrum_uses hu (single_harmonic hu hn) (by simp [inside])

theorem pair_span (hz : z ∈ sector Pair) :
    exchanges z = 2 * ((Fintype.card I:ℝ) - 1) * sqMass z := by
  apply lap_energy
  apply span_spectrum _ hz
  rintro v ⟨i,j,hij,hu,hh,he⟩
  have hm := spectrum_uses hu hh (inside_pair he)
  rw [Finset.card_pair hij, Nat.cast_ofNat,show (Fintype.card I:ℝ) - 2 + 1 =
    Fintype.card I - 1 by ring] at hm
  exact hm

end LSM.Ring
