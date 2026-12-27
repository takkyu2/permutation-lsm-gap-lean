module

public import Perm.Curvature

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM

variable {V A : Type} [Fintype V] [Fintype A]
variable (G : Net V A) (d : A → ℝ)

/-- Isomorphism of weighted graphs with displacement. Reversing the chosen
orientation negates the lifted displacement. Parallel edges stay separate. -/
def carries (d' : A → ℝ) (p : Sym V) : Prop :=
  (∀ i, G.μ (p i) = G.μ i) ∧
  ∃ s : Sym A, ∀ e, G.w (s e) = G.w e ∧
    ((G.u (s e) = p (G.u e) ∧ G.v (s e) = p (G.v e) ∧ d' (s e) = d e) ∨
     (G.u (s e) = p (G.v e) ∧ G.v (s e) = p (G.u e) ∧ d' (s e) = -d e))

def lifted (L : ℕ) (X : V → ℝ) : Prop :=
  ∀ e, ∃ m : ℤ, d e = X (G.v e) - X (G.u e) + (m : ℝ) * L

variable {G d} {p : Sym V} {d' : A → ℝ}

theorem mass_move (h : ∀ i, G.μ (p i) = G.μ i) (z : V → ℂ) :
    mass G (z ∘ p) = mass G z := by
  unfold mass
  exact Fintype.sum_equiv p _ _ (fun i => by rw [h]; rfl)

theorem anchor_move (h : ∀ i, G.μ (p i) = G.μ i) {f : V → ℝ} (hf : anchored G f) :
    anchored G (f ∘ p) := by
  unfold anchored
  exact (Fintype.sum_equiv p _ (fun i => G.μ i * f i) (fun i => by rw [h]; rfl)).trans hf

theorem plain_move (h : carries G d d' p) (z : V → ℂ) :
    plain G (z ∘ p) = plain G z := by
  obtain ⟨s,hs⟩ := h.2
  unfold plain
  refine Fintype.sum_equiv s _ _ ?_
  intro e
  obtain ⟨hw,hv|hv⟩ := hs e
  · rw [hw,hv.1,hv.2.1]; rfl
  · rw [hw,hv.1,hv.2.1,norm_sub_rev]; rfl

theorem cost_move (h : carries G d d' p) (f : V → ℝ) :
    cost G d (f ∘ p) = cost G d' f := by
  obtain ⟨s,hs⟩ := h.2
  unfold cost
  refine Fintype.sum_equiv s _ _ ?_
  intro e
  obtain ⟨hw,hv|hv⟩ := hs e <;>
    simp only [hw,hv.1,hv.2.1,hv.2.2,Function.comp_apply]
  ring

theorem carries_inv (h : carries G d d' p) : carries G d' d p.symm := by
  obtain ⟨hm,s,hs⟩ := h
  refine ⟨fun i => by simpa using (hm (p.symm i)).symm, s.symm, ?_⟩
  intro e
  obtain ⟨e,rfl⟩ := s.surjective e
  rw [s.symm_apply_apply]
  obtain ⟨hw,hv|hv⟩ := hs e
  · exact ⟨hw.symm, Or.inl (by simp [hv.1,hv.2.1,hv.2.2])⟩
  · exact ⟨hw.symm, Or.inr (by simp [hv.1,hv.2.1,hv.2.2])⟩

theorem corrector_move (h : carries G d d' p) {f g : V → ℝ}
    (hf : anchored G f) (hg : anchored G g) (cf : curvature G d = 2 * cost G d f)
    (cg : curvature G d' = 2 * cost G d' g) :
    (∀ i, g (p i) = f i) ∧ curvature G d = curvature G d' := by
  have h1 := curvature_le G d (g ∘ p)
  have h2 := curvature_le G d' (f ∘ p.symm)
  rw [cost_move h] at h1
  rw [cost_move (carries_inv h)] at h2
  have hc : curvature G d = curvature G d' := by linarith
  exact ⟨fun i => congrFun (corrector_unique G d (anchor_move h.1 hg) hf
    (by rw [cost_move h,hc,cg]) cf) i, hc⟩

theorem phase_distance (x : ℝ) : ‖cis x - 1‖^2 = 2 * (1 - Real.cos x) := by
  rw [norm_sub_sq (𝕜 := ℝ), Complex.inner,cis_norm,norm_one,one_mul]
  simp only [Complex.conj_re,cis_re]
  rw [show RCLike.re (Real.cos x) = Real.cos x from rfl]
  ring

theorem phase_bound (x : ℝ) : ‖cis x - 1‖^2 ≤ x^2 := by
  rw [phase_distance]
  have h := Real.sin_sq_le_sq (x := x / 2)
  have hc := Real.cos_two_mul' (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hc
  nlinarith [Real.sin_sq_add_cos_sq (x/2)]

theorem period (L : ℕ) (hL : 0 < L) (m : ℤ) :
    cis (k L * (m * (L:ℝ))) = 1 := by
  have hn : (L:ℝ) ≠ 0 := by positivity
  have he : k L * (m * (L:ℝ)) = m * (2 * Real.pi) := by unfold k; field_simp
  rw [he,cis]
  push_cast
  rw [mul_assoc]
  exact Complex.exp_int_mul_two_pi_mul_I m

omit [Fintype V] in
theorem wave_unit (q : ℝ) (X f : V → ℝ) (i : V) : ‖wave q X f i‖ = 1 := cis_norm _

theorem wave_mass (G : Net V A) (q : ℝ) (X f : V → ℝ) : mass G (wave q X f) = 1 := by
  simp [mass, wave_unit,G.prob]

theorem wave_energy {L : ℕ} (hL : 0 < L) {X : V → ℝ} (hx : lifted G d L X) (f : V → ℝ) :
    plain G (wave (k L) X f) ≤ k L ^ 2 * cost G d f := by
  rw [plain,cost,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  obtain ⟨m,hm⟩ := hx e
  let r := k L * (d e + f (G.v e) - f (G.u e))
  have he : wave (k L) X f (G.v e) = cis r * wave (k L) X f (G.u e) := by
    unfold wave
    rw [← cis_add,show r + k L * (X (G.u e) + f (G.u e)) =
        k L * (X (G.v e) + f (G.v e)) + k L * (m * (L:ℝ)) by unfold r; rw [hm]; ring,
      cis_add,period L hL,mul_one]
  rw [he, ← sub_one_mul, norm_mul,wave_unit,mul_one,mul_left_comm (k L ^ 2), ← mul_pow]
  exact mul_le_mul_of_nonneg_left (phase_bound r) (G.wpos e).le

end LSM
