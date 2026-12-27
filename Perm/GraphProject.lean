module

public import Perm.Winding

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM

variable {I V A : Type} [Fintype I] [DecidableEq I] [Fintype V] [Fintype A]
variable (G : Net V A) (R : Relabel I V)

def stGap (i : I) := bottom (mass G) (plain G) (Gtag R i)
def ensemble (z : I → V → ℂ) : Prop :=
  ∀ (s : Sym I) (i : I), z (s i) ∘ R s = z i
def netSym : Prop := ∀ s, carries G (fun _ => 0) (fun _ => 0) (R s)

def embed : (V → ℂ) →ₗ[ℂ] EuclideanSpace ℂ V where
  toFun z := WithLp.toLp 2 fun v => (Real.sqrt (G.μ v) : ℂ) * z v
  map_add' z y := by ext i; simp [mul_add]
  map_smul' c z := by ext i; simp; ring

def grad : (V → ℂ) →ₗ[ℂ] EuclideanSpace ℂ A where
  toFun z := WithLp.toLp 2 fun e => (Real.sqrt (G.w e) : ℂ) * (z (G.v e) - z (G.u e))
  map_add' z y := by ext i; simp; ring
  map_smul' c z := by ext i; simp; ring

theorem embed_sq (z : V → ℂ) : ‖embed G z‖^2 = mass G z := by
  rw [EuclideanSpace.norm_sq_eq,mass]
  apply Finset.sum_congr rfl
  intro i _
  change ‖(Real.sqrt (G.μ i) : ℂ) * z i‖^2 = _
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (G.mpos i).le]

theorem grad_sq (z : V → ℂ) : ‖grad G z‖^2 = plain G z := by
  rw [EuclideanSpace.norm_sq_eq,plain]
  apply Finset.sum_congr rfl
  intro i _
  change ‖(Real.sqrt (G.w i) : ℂ) * (z (G.v i) - z (G.u i))‖^2 = _
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (G.wpos i).le]

omit [DecidableEq I] [Fintype V] in
theorem subtract_mean {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M : (V → ℂ) →ₗ[ℂ] E) (z : I → V → ℂ) (i : I)
    (ha : ∀ j, ‖M (z j)‖^2 = ‖M (z i)‖^2)
    (hb : ∀ j, ‖M (active z j)‖^2 = ‖M (active z i)‖^2) :
    ‖M (active z i)‖^2 = ‖M (z i)‖^2 - ‖M (mean z)‖^2 := by
  let _ : Nonempty I := ⟨i⟩
  have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have hc : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast hn
  have hs : ∑ j, M (z j) = (Fintype.card I : ℂ) • M (mean z) := by
    rw [mean,map_smul,smul_inv_smul₀ hc,map_sum]
  have hh (j : I) : ‖M (active z i)‖^2 = ‖M (z i)‖^2 -
      2 * (⟪M (mean z), M (z j)⟫_ℂ).re + ‖M (mean z)‖^2 := by
    conv_lhs => rw [← hb j, active,map_sub,norm_sub_sq (𝕜 := ℂ),ha j,inner_re_symm]
    rfl
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hh j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul,← Finset.mul_sum,← Complex.re_sum,← inner_sum, hs,inner_smul_right] at ht
  rw [← Complex.ofReal_natCast,Complex.re_ofReal_mul,norm_cast_inner] at ht
  apply mul_left_cancel₀ hn
  linarith only [ht]

variable {R G} {z : I → V → ℂ}

omit [Fintype V] [DecidableEq I] in
theorem mean_invariant (hz : ensemble R z) (s : Sym I) :
    mean z ∘ R s = mean z := by
  funext v
  conv_lhs => rw [Function.comp_apply,← mean_equiv s z]
  have hh (i : I) : z (s i) (R s v) = z i v := congrFun (hz s i) v
  simp only [mean,Pi.smul_apply,Finset.sum_apply,hh]

omit [Fintype V] [DecidableEq I] in
theorem active_cov (hz : ensemble R z) : ensemble R (active z) := by
  intro s i
  change (z (s i) ∘ R s) - (mean z ∘ R s) = z i - mean z
  rw [hz,mean_invariant hz]

omit [Fintype V] in
theorem active_st (hz : ensemble R z) (i : I) : Gtag R i (active z i) := by
  let _ : Nonempty I := ⟨i⟩
  have hv := active_cov hz
  have hr (s : Sym I) (j : I) : active z j ∘ R s = active z (s⁻¹ j) := by
    simpa only [show s (s⁻¹ j) = j from s.apply_symm_apply j] using hv s (s⁻¹ j)
  refine ⟨?_,fun s h => by simpa only [h] using hv s i⟩
  let B := fun j => mean (fun s => active z j ∘ R s)
  have hb (j : I) : B j = B i := by
    let g : Sym I := Equiv.swap i j
    have he : active z j ∘ R g = active z i := by simpa [g] using hv g i
    unfold B
    conv_lhs => rw [← mean_equiv (Equiv.mulLeft g)]
    simp only [Equiv.coe_mulLeft,map_mul]
    change mean (fun s => (active z j ∘ R g) ∘ R s) = _
    rw [he]
  change B i = 0
  rw [← mean_const (J := I) (B i)]
  have he : (fun _ : I => B i) = B := funext fun j => (hb j).symm
  rw [he]
  unfold B
  rw [mean_mean]
  have ht (s : Sym I) : mean (fun j => active z j ∘ R s) = 0 := by
    simp only [hr]
    rw [mean_equiv s⁻¹ (active z)]
    unfold active
    rw [mean_sub,mean_const,sub_self]
  simp only [ht,mean_const]

omit [Fintype I] in
theorem ensemble_constants (h : netSym G R) (hz : ensemble R z) (i j : I) :
    mass G (z j) = mass G (z i) ∧ plain G (z j) = plain G (z i) := by
  let g : Sym I := Equiv.swap i j
  have hg : z j ∘ R g = z i := by simpa only [g, Equiv.swap_apply_left] using hz g i
  exact ⟨by rw [← mass_move (h g).1 (z j),hg], by rw [← plain_move (h g) (z j),hg]⟩

theorem active_mass (h : netSym G R) (hz : ensemble R z) (i : I) :
    mass G (active z i) = mass G (z i) - mass G (mean z) := by
  simp only [← embed_sq]
  apply subtract_mean
  · intro j
    simp only [embed_sq]
    exact (ensemble_constants h hz i j).1
  · intro j
    simp only [embed_sq]
    exact (ensemble_constants h (active_cov hz) i j).1

theorem active_plain (h : netSym G R) (hz : ensemble R z) (i : I) :
    plain G (active z i) = plain G (z i) - plain G (mean z) := by
  simp only [← grad_sq]
  apply subtract_mean
  · intro j
    simp only [grad_sq]
    exact (ensemble_constants h hz i j).2
  · intro j
    simp only [grad_sq]
    exact (ensemble_constants h (active_cov hz) i j).2

theorem graph_st_trial (h : netSym G R) (hz : ensemble R z) (i : I) :
    mass G (active z i) * stGap G R i ≤ plain G (z i) := by
  by_cases ht : active z i = 0
  · simpa [ht,mass] using plain_nn G (z i)
  rw [mul_comm]
  have hw := mass_pos G ht
  have hh := (le_div_iff₀ hw).mp (trial (W := mass G) (plain_nn G) (active_st hz i) hw)
  rw [active_plain h hz i] at hh
  exact hh.trans (sub_le_self _ (plain_nn G _))

theorem active_distance {y : I → V → ℂ} (h : netSym G R)
    (hz : ensemble R z) (hy : ensemble R y) (i : I) :
    Real.sqrt (mass G (active z i)) ≤
      Real.sqrt (mass G (active y i)) + Real.sqrt (mass G (z i - y i)) := by
  have hd : ensemble R (fun i => z i - y i) := by
    intro s j
    change z (s j) ∘ R s - y (s j) ∘ R s = z j - y j
    rw [hz,hy]
  have he := active_mass h hd i
  simp only [active,mean_sub] at he
  rw [sub_sub_sub_comm] at he
  have hh := Real.sqrt_le_sqrt (he.le.trans (sub_le_self _ (mass_nn G _)))
  have ht : Real.sqrt (mass G (active z i)) ≤ Real.sqrt (mass G (active y i)) +
      Real.sqrt (mass G (active z i - active y i)) := by
    simp only [← embed_sq,Real.sqrt_sq (norm_nonneg _),map_sub]
    rw [add_comm]
    exact norm_le_norm_sub_add _ _
  exact ht.trans (add_le_add le_rfl hh)

omit [Fintype I] [DecidableEq I] in
theorem phase_distance_mass (G : Net V A) (q : ℝ) (X f : V → ℝ) :
    mass G (wave q X 0 - wave q X f) ≤ q^2 * metric G f := by
  rw [mass,metric,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  have he : wave q X 0 v - wave q X f v =
      -(cis (q*f v) - 1) * cis (q*X v) := by
    simp only [wave,Pi.zero_apply,add_zero,mul_add,cis_add]; ring
  rw [Pi.sub_apply,he,norm_mul,norm_neg,cis_norm,mul_one,mul_left_comm (q^2),← mul_pow]
  exact mul_le_mul_of_nonneg_left (phase_bound _) (G.mpos v).le

end LSM
