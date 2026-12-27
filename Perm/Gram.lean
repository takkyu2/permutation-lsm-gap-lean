module

public import Perm.Coefficients

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM

variable {I E : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {L : Labels I E}
  {H : E →ₗ[ℂ] E} {Ω : E} {V : I → E} {χ : I → ℂ}

theorem Phi_trace (hv : cov L V) (hχ : ∑ i, χ i = 0) (hn : 1 < Fintype.card I)
    (T : E →ₗ[ℂ] E) (ht : ∀ g x, T (L.R g x) = L.R g (T x)) :
    ((Fintype.card I:ℝ)-1) * en T (Phi χ V) =
      Fintype.card I * ∑ i, ‖χ i‖^2 * en T (Q L i (V i)) := by
  let n : ℝ := Fintype.card I
  let y := Phi χ V
  have hp : 1 < n := by unfold n;exact_mod_cast hn
  have hh (i : I) : en T (Q L i y) = (⟪y,T (Q L i y)⟫_ℂ).re := by
    have he (x) : T (Q L i x) = Q L i (T x) := by
      simp only [Q, boson, marked, mean, map_sub, map_smul, map_sum, ht]
    rw [en,← Q_self,← he,Q_eq (Q_st L i y)]
  have hx (i : I) : (n-1)^2 * (⟪y,T (Q L i y)⟫_ℂ).re =
      n^2 * (‖χ i‖^2 * en T (Q L i (V i))) := by
    have h := congrArg (en T) (Phi_component hv hχ i)
    rw [complex_scale,complex_scale,complex_scale,← Complex.ofReal_natCast,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.norm_real,
      Real.norm_eq_abs,sq_abs] at h
    rw [← hh]
    exact h
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hx i)
  rw [← Finset.mul_sum,← Finset.mul_sum] at he
  have hy : (n-1) * (∑ i, (⟪y,T (Q L i y)⟫_ℂ).re) = n * en T y :=
    span_sum (Phi_standard hv hχ) T
  change (n-1) * en T y = n * _
  apply mul_left_cancel₀ (show n ≠ 0 by linarith)
  linear_combination he - (n-1) * hy

omit [DecidableEq I] in
theorem id_energy (x : E) : en (LinearMap.id (R := ℂ)) x = ‖x‖^2 := norm_cast_inner x

theorem Phi_norm (hv : cov L V) (hV : ∀ i, ‖V i‖ = 1) (hχ : ∑ i, χ i = 0)
    (hn : 1 < Fintype.card I) :
    ‖Phi χ V‖^2 = (∑ i, ‖χ i‖^2) * (Fintype.card I - sf V) / ((Fintype.card I:ℝ)-1) := by
  have hh := Phi_trace hv hχ hn (LinearMap.id (R := ℂ)) (fun _ _ => rfl)
  simp only [id_energy,fun i => cov_norm hv i (hV i),← Finset.sum_mul] at hh
  have hp : (1:ℝ) < Fintype.card I := by exact_mod_cast hn
  rw [eq_div_iff (sub_pos.mpr hp).ne',mul_comm,hh]
  have h0 : (Fintype.card I:ℝ) ≠ 0 := by linarith
  field_simp

variable {U : I → Un E} {D : E →ₗ[ℂ] E} {T B : I → E →ₗ[ℂ] E} {q : ℝ}

theorem Phi_fsum (h : Ground L H Ω) (a : Nearest H U D T B q)
    (u : ∀ (g : Sym I) i x, L.R g (U i x) = U (g i) (L.R g x))
    (hχ : ∑ i, χ i = 0) (hn : 1 < Fintype.card I) :
    (en H (Phi χ (fun i => U i Ω)) + en H (Phi (fun i => conj (χ i))
      (fun i => (U i).symm Ω))) / 2 =
      (∑ i, ‖χ i‖^2) * (1-Real.cos q) * kappa T B Ω := by
  have hp : cov L (fun j => U j Ω) := fun g j => by rw [u, h.symm]
  have hh := Phi_trace hp hχ hn H h.inv
  have hc : ∑ i, conj (χ i) = 0 := by rw [← map_sum,hχ,map_zero]
  have hm := Phi_trace (inverse_cov h u) hc hn H h.inv
  have he := congrArg₂ (· + ·) hh hm
  simp only [← mul_add,← Finset.sum_add_distrib,Complex.norm_conj,projected_sum h a u,
    ← Finset.sum_mul] at he
  have hn' : (1:ℝ) < Fintype.card I := by exact_mod_cast hn
  have h0 : (Fintype.card I:ℝ) ≠ 0 := by linarith
  apply mul_left_cancel₀ (sub_pos.mpr hn').ne'
  field_simp at he ⊢
  linarith only [he]

end LSM
