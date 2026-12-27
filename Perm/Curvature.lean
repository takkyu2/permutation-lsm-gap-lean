module

public import Perm.GroundBand

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM

variable {V A : Type} [Fintype V] [Fintype A]
variable (G : Net V A) (d : A → ℝ)

theorem derivative_zero : deriv (band G d) 0 = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact Eventually.of_forall fun a => (band_zero G d).le.trans (band_nn G d a)

theorem quadratic_limit :
    Tendsto (fun a => band G d a / a^2) (𝓝[≠] 0) (𝓝 (curvature G d / 2)) := by
  have h := (smooth_band G d).1
  have h1 : ContDiffAt ℝ 1 (deriv (band G d)) 0 := h.derivWithin (by norm_num)
  have h2 := (h1.differentiableAt (by norm_num)).hasDerivAt.tendsto_slope_zero
  simp only [zero_add,derivative_zero,sub_zero,smul_eq_mul] at h2
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := deriv (band G d)) (g' := fun t => 2*t)
    ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [(h.eventually (by norm_num)).filter_mono nhdsWithin_le_nhds] with a ha
    exact (ha.differentiableAt (by norm_num)).hasDerivAt
  · exact Eventually.of_forall fun a => by simpa using (hasDerivAt_id' a).fun_pow 2
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact mul_ne_zero (by norm_num) ha
  · simpa using h.continuousAt.continuousWithinAt (s := {0}ᶜ) |>.tendsto
  · have ht : ContinuousAt (fun a : ℝ => a^2) 0 := by fun_prop
    simpa using ht.continuousWithinAt (s := {0}ᶜ) |>.tendsto
  · apply (h2.div_const 2).congr'
    exact Eventually.of_forall fun a => by simp [div_eq_mul_inv]; ring

theorem cis_deriv (t : ℝ) :
    HasDerivAt (fun a : ℝ => cis (a*t)) (t * Complex.I) 0 := by
  simpa [cis] using (((hasDerivAt_id' (0:ℝ)).mul_const t).ofReal_comp.mul_const Complex.I).cexp

def tangentCost (b : V → ℂ) :=
  ∑ e, G.w e * ‖(d e : ℂ) * Complex.I + b (G.v e) - b (G.u e)‖^2

theorem edge_limit {z : ℝ → V → ℂ} {b : V → ℂ}
    (hz : z 0 = 1) (hb : HasDerivAt z b 0) (e : A) :
    Tendsto (fun a => ‖diff G d a (z a) e‖^2 / a^2) (𝓝[≠] 0)
      (𝓝 (‖(d e:ℂ) * Complex.I + b (G.v e) - b (G.u e)‖^2)) := by
  have h := hasDerivAt_pi.mp hb
  have ht := ((cis_deriv (d e)).fun_mul (h (G.v e))).fun_sub (h (G.u e))
  have hh := ht.tendsto_slope_zero.norm.pow 2
  simp only [zero_add,zero_mul,cis_zero,hz,Pi.one_apply,mul_one,one_mul,sub_self,sub_zero,
    norm_smul,norm_inv,Real.norm_eq_abs,mul_pow,inv_pow, sq_abs] at hh
  simp only [diff, div_eq_inv_mul]
  exact hh

theorem form_limit {z : ℝ → V → ℂ} {b : V → ℂ}
    (hz : z 0 = 1) (hb : HasDerivAt z b 0) :
    Tendsto (fun a => form G d a (z a) / a^2) (𝓝[≠] 0) (𝓝 (tangentCost G d b)) := by
  simp only [form, tangentCost, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun e _ => (edge_limit G d hz hb e).const_mul (G.w e)

theorem mass_limit {z : ℝ → V → ℂ} {b : V → ℂ}
    (hz : z 0 = 1) (hb : HasDerivAt z b 0) :
    Tendsto (fun a => band G d a * mass G (z a) / a^2)
      (𝓝[≠] 0) (𝓝 (curvature G d / 2)) := by
  have hc : Continuous (mass G) := by unfold mass; fun_prop
  have hm : Tendsto (fun a => mass G (z a)) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [hz,mass_one,Function.comp_def] using
      ((hc.continuousAt.comp hb.continuousAt).continuousWithinAt (s := {0}ᶜ)).tendsto
  have hv := (quadratic_limit G d).mul hm
  simpa only [mul_one,div_mul_eq_mul_div] using hv

theorem tangent_bound (b : V → ℂ) : curvature G d / 2 ≤ tangentCost G d b := by
  let z := fun t : ℝ => (1 : V → ℂ) + t • b
  have hz : z 0 = 1 := by simp [z]
  have hb : HasDerivAt z b 0 := by
    simpa [z] using (((hasDerivAt_id' (0:ℝ)).smul_const b).const_add (1 : V → ℂ))
  exact le_of_tendsto_of_tendsto (mass_limit G d hz hb) (form_limit G d hz hb)
    (Eventually.of_forall fun a => div_le_div_of_nonneg_right (band_trial G d a (z a)) (sq_nonneg a))

theorem tangent_split (b : V → ℂ) : tangentCost G d b =
    plain G (fun i => ((b i).re : ℂ)) + cost G d (fun i => (b i).im) := by
  rw [tangentCost,plain,cost,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem tangent_phase (f : V → ℝ) : tangentCost G d (imaginary f) = cost G d f := by
  rw [tangent_split]
  simp [plain,imaginary]

theorem curvature_le (f : V → ℝ) : curvature G d / 2 ≤ cost G d f := by
  rw [← tangent_phase]
  exact tangent_bound G d _

theorem expect_deriv {z : ℝ → V → ℂ} {b : V → ℂ}
    (hb : HasDerivAt z b 0) (he : ∀ᶠ a in 𝓝 0, expect G (z a) = 1) :
    expect G b = 0 := by
  have ht : HasDerivAt (fun t => expect G (z t)) (expect G b) 0 := by
    unfold expect
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hb i).const_mul _
  exact ht.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

theorem tangent_exact :
    ∃ (f : V → ℝ) (z : ℝ → V → ℂ),
      anchored G f ∧ curvature G d = 2 * cost G d f ∧
      z 0 = 1 ∧ HasDerivAt z (imaginary f) 0 ∧
      ∀ᶠ a in 𝓝 0, expect G (z a) = 1 ∧
        form G d a (z a) = band G d a * mass G (z a) := by
  obtain ⟨z,hz,hc,he⟩ := (smooth_band G d).2
  let b := deriv z 0
  let f := fun i => (b i).im
  have hb : HasDerivAt z b 0 := (hc.differentiableAt (by norm_num)).hasDerivAt
  have hv := tendsto_nhds_unique (form_limit G d hz hb)
    ((mass_limit G d hz hb).congr' ((he.filter_mono nhdsWithin_le_nhds).mono
      fun a ha => congrArg (· / a^2) ha.2.1.symm))
  rw [tangent_split] at hv
  let r := fun i => ((b i).re : ℂ)
  change plain G r + cost G d f = curvature G d / 2 at hv
  have hr : plain G r = 0 := by linarith only [hv,plain_nn G r,curvature_le G d f]
  have h0 := expect_deriv G hb (he.mono fun _ ha => ha.1)
  have hm : expect G r = 0 := by
    have ht := congrArg Complex.re h0
    simp only [expect,Complex.re_sum,Complex.re_ofReal_mul,Complex.zero_re] at ht
    simp only [expect,r,← Complex.ofReal_mul,← Complex.ofReal_sum,ht,Complex.ofReal_zero]
  have hz' := kernel_zero G hr hm
  have hbf : b = imaginary f := by
    funext i
    have hi : (b i).re = 0 := Complex.ofReal_eq_zero.mp (congrFun hz' i)
    apply Complex.ext <;> simp [imaginary,f,hi]
  have ha : anchored G f := by
    have ht := congrArg Complex.im h0
    simpa [anchored,expect,Complex.im_sum,f] using ht
  exact ⟨f,z,ha,by linarith only [hr,hv],hz,hbf ▸ hb,he.mono fun _ hh => ⟨hh.1,hh.2.1⟩⟩

theorem corrector_unique {f g : V → ℝ} (hf : anchored G f) (hg : anchored G g)
    (cf : curvature G d = 2 * cost G d f) (cg : curvature G d = 2 * cost G d g) : f = g := by
  let r := fun i => ((f i - g i:ℝ) : ℂ)
  let mid := fun i => (f i + g i) / 2
  have he : plain G r + 4 * cost G d mid = 2 * cost G d f + 2 * cost G d g := by
    simp only [plain,cost,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp [r,mid,Complex.sq_norm,Complex.normSq_apply]
    ring
  have hr : plain G r = 0 := by
    linarith only [he,cf,cg,curvature_le G d mid,plain_nn G r]
  have hm : expect G r = 0 := by
    unfold anchored at hf hg
    simp only [expect,r,← Complex.ofReal_mul,← Complex.ofReal_sum,mul_sub,Finset.sum_sub_distrib,
      hf,hg,sub_self,Complex.ofReal_zero]
  have hk := kernel_zero G hr hm
  exact funext fun i => sub_eq_zero.mp (Complex.ofReal_eq_zero.mp (congrFun hk i))

theorem metric_exact :
    ∃ (f : V → ℝ) (z : ℝ → V → ℂ),
      anchored G f ∧ curvature G d = 2 * cost G d f ∧
      (∀ g, cost G d f ≤ cost G d g) ∧
      z 0 = 1 ∧ HasDerivAt z (imaginary f) 0 ∧
      mass G (deriv z 0) = metric G f ∧
      (∀ᶠ a in 𝓝 0, mass G (z a) = 1 ∧ form G d a (z a) = band G d a) := by
  obtain ⟨f,z,hf,he,hz,hb,hev⟩ := tangent_exact G d
  let c := fun t => (↑(Real.sqrt (mass G (z t))) : ℂ)⁻¹
  have hc : c 0 = 1 := by simp [c,hz]
  have hw (i : V) : HasDerivAt (fun t => G.μ i * ‖z t i‖^2) 0 0 := by
    simpa [hz,Complex.inner,imaginary] using
      (hasDerivAt_pi.mp hb i).norm_sq.const_mul (G.μ i)
  have hm : HasDerivAt (fun t => mass G (z t)) 0 0 := by
    simpa [mass] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hw i)
  have hd : HasDerivAt c 0 0 := by
    have ht := (hm.sqrt (by simp [hz])).ofReal_comp.fun_inv (by simp [hz])
    simpa only [zero_div,Complex.ofReal_zero,neg_zero] using ht
  have hd' : HasDerivAt (fun t => c t • z t) (imaginary f) 0 := by
    simpa [hc] using hd.fun_smul hb
  refine ⟨f,_,hf,he,fun g => by linarith only [he,curvature_le G d g],?_,hd',?_,?_⟩
  · rw [hc,hz,one_smul]
  · rw [hd'.deriv]
    simp [mass,metric,imaginary]
  · filter_upwards [hev] with a ha
    have hn : 0 < mass G (z a) := by
      apply mass_pos
      intro ht
      have hh := ha.1
      simp [ht,expect] at hh
    have hca : ‖c a‖^2 * mass G (z a) = 1 := by
      simp only [c,norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,
        Real.sq_sqrt hn.le,inv_mul_cancel₀ hn.ne']
    rw [mass_smul,form_smul,ha.2,mul_left_comm _ (band G d a),hca,mul_one]
    exact ⟨rfl,rfl⟩

end LSM
