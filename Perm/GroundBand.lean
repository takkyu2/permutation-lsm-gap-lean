module

public import Perm.Implicit

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM

variable {V A : Type} [Fintype V] [Fintype A]
variable (G : Net V A) (d : A → ℝ)

def residual (a l : ℝ) (x y : V → ℂ) :=
  (∑ e, (G.w e : ℂ) * conj (diff G d a x e) * diff G d a y e) -
  l * (∑ i, (G.μ i : ℂ) * conj (x i) * y i)

theorem residual_self (a l : ℝ) (x : V → ℂ) :
    residual G d a l x x = (↑(form G d a x - l * mass G x) : ℂ) := by
  rw [residual, ← lap_form, form_self, Complex.ofReal_sub, Complex.ofReal_mul]
  simp only [mul_assoc, conj_sq, mass, Complex.ofReal_sum, Complex.ofReal_mul]

theorem residual_conj (a l : ℝ) (x y : V → ℂ) :
    conj (residual G d a l x y) = residual G d a l y x := by
  simp only [residual,map_sub,map_mul,map_sum,Complex.conj_ofReal,starRingEnd_self_apply]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem residual_sub (a l : ℝ) (x y z : V → ℂ) (c : ℂ) :
    residual G d a l x (y - c • z) =
    residual G d a l x y - c * residual G d a l x z := by
  have hh (e : A) : diff G d a (y - c • z) e =
      diff G d a y e - c * diff G d a z e := by
    simp only [diff,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
  simp only [residual,hh,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
  rw [sub_sub_sub_comm]
  simp only [Finset.mul_sum]
  congr 2 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem resid_zero {a : ℝ} {z : V → ℂ} {l : ℂ}
    (h : ∀ i, lap G d a z i = l * G.μ i * z i) (he : expect G z = 1) :
    ∀ x, residual G d a l.re x z = 0 := by
  have hn : z ≠ 0 := by intro hx; simp [hx,expect] at he
  have ht : ∀ x, ∑ e, (G.w e : ℂ) * conj (diff G d a x e) * diff G d a z e =
      l * (∑ i, (G.μ i : ℂ) * conj (x i) * z i) := by
    intro x
    rw [← lap_form, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [h]; ring
  have hf : (form G d a z : ℂ) = l * mass G z := by
    rw [← form_self, lap_form, ht]
    simp only [mul_assoc, conj_sq, mass, Complex.ofReal_sum, Complex.ofReal_mul]
  have him : l.im = 0 := by
    have hi := congrArg Complex.im hf
    simp only [Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,mul_zero,zero_add] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_right (mass_pos G hn).ne'
  have hl : (l.re : ℂ) = l := by apply Complex.ext <;> simp [him]
  intro x
  rw [residual, ht, hl, sub_self]

theorem perpendicular {l : ℝ → ℝ} (hl : ContinuousAt l 0) (hz : l 0 = 0) :
    ∀ᶠ a in 𝓝 0, ∀ x : V → ℂ, expect G x = 0 → x ≠ 0 →
      l a * mass G x < form G d a x := by
  let S := Metric.sphere (0 : V → ℂ) 1 ∩ {x | expect G x = 0}
  have hs : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_eq (by unfold expect; fun_prop) continuous_const)
  have ht : ∀ᶠ a in 𝓝 0, ∀ x ∈ S, l a * mass G x < form G d a x := by
    apply hs.eventually_forall_of_forall_eventually
    intro x hx
    have hx0 : x ≠ 0 := by
      intro he
      have hh := hx.1
      simp [he] at hh
    have hx1 : 0 < plain G x :=
      (plain_nn G x).lt_of_ne (fun he => hx0 (kernel_zero G he.symm hx.2))
    have hr : ContinuousAt (fun p : ℝ × (V → ℂ) => form G d p.1 p.2) (0,x) := by
      unfold form diff cis
      fun_prop
    have hl' : ContinuousAt (fun p : ℝ × (V → ℂ) => l p.1 * mass G p.2) (0,x) := by
      refine ContinuousAt.mul ?_ ?_
      · exact ContinuousAt.comp (f := Prod.fst) (x := (0,x)) hl continuousAt_fst
      · unfold mass
        fun_prop
    exact (hl'.eventually_lt hr (by simpa [hz] using hx1))
  filter_upwards [ht] with a ha
  intro x hx hx0
  let c := (‖x‖ : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (by exact_mod_cast (norm_ne_zero_iff.mpr hx0))
  have hh := ha (c • x) ⟨by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul]
    simp [c,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)], by
    change expect G (c • x) = 0
    rw [expect_smul,hx,mul_zero]⟩
  rw [form_smul,mass_smul,mul_left_comm] at hh
  exact lt_of_mul_lt_mul_left hh (sq_nonneg _)

theorem lowest {z : ℝ → V → ℂ} {l : ℝ → ℂ} (hl : ContinuousAt l 0) (hz : l 0 = 0)
    (he : ∀ᶠ a in 𝓝 0, expect G (z a) = 1 ∧
      ∀ i, lap G d a (z a) i = l a * G.μ i * z a i) :
    ∀ᶠ a in 𝓝 0, band G d a = (l a).re ∧
      form G d a (z a) = band G d a * mass G (z a) ∧
      ∀ x, form G d a x = band G d a * mass G x → x = expect G x • z a := by
  have hc : ContinuousAt (fun t => (l t).re) 0 := Complex.continuous_re.continuousAt.comp hl
  filter_upwards [perpendicular G d hc (by simp [hz]),he] with a ha hh
  have hk := resid_zero G d hh.2 hh.1
  have h0 := hk (z a)
  rw [residual_self,Complex.ofReal_eq_zero,sub_eq_zero] at h0
  have hr (x : V → ℂ) (hx : x ≠ expect G x • z a) :
      (l a).re * mass G x < form G d a x := by
    let y := x - expect G x • z a
    have hy : expect G y = 0 := by
      unfold y
      rw [expect_sub,expect_smul,hh.1,mul_one,sub_self]
    have hp := ha y hy (sub_ne_zero.mpr hx)
    have hc' : residual G d a (l a).re y y = residual G d a (l a).re x x := by
      conv_lhs => rhs; unfold y
      rw [residual_sub, hk, mul_zero,sub_zero,← residual_conj]
      unfold y
      rw [residual_sub,hk,mul_zero,sub_zero,residual_conj]
    rw [residual_self,residual_self,Complex.ofReal_inj] at hc'
    linarith
  have hb : band G d a = (l a).re := by
    apply le_antisymm
    · have hn : z a ≠ 0 := by
        intro ht
        have hh' := hh.1
        simp [ht,expect] at hh'
      exact le_of_mul_le_mul_right ((band_trial G d a (z a)).trans h0.le) (mass_pos G hn)
    · apply lower (P := fun _ => True) (W := mass G) (B := form G d a) ⟨1,trivial,by simp⟩
      intro x _ _
      by_cases hx : x = expect G x • z a
      · rw [hx,mass_smul,form_smul,h0,mul_left_comm]
      · exact (hr x hx).le
  rw [hb]
  exact ⟨rfl,h0,fun x hx => Classical.byContradiction fun hn => (hr x hn).ne hx.symm⟩

theorem smooth_band :
    ContDiffAt ℝ 2 (band G d) 0 ∧
    ∃ z : ℝ → V → ℂ, z 0 = 1 ∧ ContDiffAt ℝ 2 z 0 ∧
      ∀ᶠ a in 𝓝 0, expect G (z a) = 1 ∧
        form G d a (z a) = band G d a * mass G (z a) ∧
        ∀ x, form G d a x = band G d a * mass G x → x = expect G x • z a := by
  obtain ⟨z,l,hz,hl,zc,lc,he⟩ := branch G d
  have hm := lowest G d lc.continuousAt hl he
  have hd : ContDiffAt ℝ 2 (fun t => (l t).re) 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp _ lc
  exact ⟨hd.congr_of_eventuallyEq (hm.mono fun _ h => h.1),
    z,hz,zc,(he.and hm).mono fun _ h => ⟨h.1.1,h.2.2⟩⟩

end LSM
