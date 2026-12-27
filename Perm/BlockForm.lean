module

public import Perm.FixedDensity

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Block

open Function LSM.Fiber Relation
variable {N M : ℕ} [NeZero M]

variable {t v : ℝ} (ht : 0 < t) (hv : 0 < v)
include ht hv

theorem identity (hm : 1 < M) (i : Fin N) :
    gap0 M t v i = stGap (graph N hm ht hv) (rel N M) i := by
  change bottom _ (form (graph N hm ht hv) (disp i) 0) _ = _
  rw [show form (graph N hm ht hv) (disp i) 0 = plain _ from funext (form_zero _ _)]
  rfl

theorem block_bounds (hn : 1 < N) (hm : 1 < M) (i : Fin N) :
    band0 M t v i 0 = 0 ∧ ContDiffAt ℝ 2 (band0 M t v i) 0 ∧
    (∀ z, form0 t v i 0 z = 0 ↔ ∀ x y : X N M, z x = z y) ∧
    (∃ z, Gtag (rel N M) i z ∧ z ≠ 0) ∧
    t * dispersion (k (M+M)) ≤ gap0 M t v i ∧
    0 ≤ bend0 M t v i ∧ bend0 M t v i ≤ 2*t*((M:ℝ)-1)/(N*M) := by
  let G := graph N hm ht hv
  refine ⟨band_zero G (disp i),(smooth_band G (disp i)).1,?_,sector_ne hn hm i,?_,?_,
    twist_upper ht hv hm i⟩
  · intro z
    change form G (disp i) 0 z = 0 ↔ _
    rw [form_zero]
    exact ⟨form_kernel G,fun h => by simp [plain,show ∀ e, z (G.v e) = z (G.u e) from
      fun _ => h _ _]⟩
  · rw [identity ht hv hm]
    exact lower_bound ht hv hn hm i
  · obtain ⟨f,_,_,he,_⟩ := LSM.metric_exact G (disp i)
    change 0 ≤ curvature G (disp i)
    rw [he]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ =>
      mul_nonneg (G.wpos e).le (sq_nonneg _))

theorem block_limit :
    Tendsto (fun n => bend0 (m n) t v (0 : Fin (size n))) atTop (𝓝 0) ∧
    (∀ c < Real.pi^2 * t, ∀ᶠ n in atTop,
      c < (size n:ℝ)^2 * gap0 (m n) t v (0 : Fin (size n))) ∧
    ∀ (C : ℝ) (ε : ℕ → ℝ), Tendsto (fun n => (size n:ℝ)^2 * ε n) atTop (𝓝 0) →
    ∀ᶠ n in atTop, C * (k (size n))^2 * bend0 (m n) t v (0 : Fin (size n)) / 2 + ε n <
      gap0 (m n) t v (0 : Fin (size n)) := by
  have he (n) : gap0 (m n) t v (0 : Fin (size n)) = finiteGap ht hv n :=
    identity ht hv (by unfold m; omega) _
  simp_rw [he]
  exact ⟨(finite_limits ht hv).1,(finite_limits ht hv).2,failure ht hv⟩

omit ht hv in
theorem symmetry (i : Fin N) (s : Sym (Fin N)) (a : ℝ) (z : X N M → ℂ) :
    form0 t v i a (z ∘ shift N M) = form0 t v i a z ∧
    form0 t v i a (z ∘ rel N M s) = form0 t v (s i) a z ∧
    (∀ y : X N M, site i (shift N M y) = site i y + 1) ∧
    (∀ y : X N M, site (s i) (rel N M s y) = site i y) := by
  refine ⟨?_,?_,?_,?_⟩
  · refine Fintype.sum_equiv (changeEdge 1 (shift N M)) _ _ fun e => ?_
    rw [change_start]
    cases e with
    | inl => rfl
    | inr x =>
      change _ = v / volume N M * ‖cis (a * 0) * z (move (shift N M x)) - z (shift N M x)‖^2
      rw [shift_move]; rfl
  · refine Fintype.sum_equiv (changeEdge s (rel N M s)) _ _ fun e => ?_
    rw [change_start,change_stop]
    have hd : disp (s i) (changeEdge s (rel N M s) e) = disp i e := by
      cases e with
      | inr => rfl
      | inl u =>
        change r (s i) (stop (changeEdge s (rel N M s) (.inl u))) -
          r (s i) (start (changeEdge s (rel N M s) (.inl u))) = _
        rw [change_stop,change_start,r_rel,r_rel]
        rfl
    rw [hd]
    cases e <;> rfl
  · intro y
    change y.1 + 1 + ((y.2 i).val:ZMod (M+1)) = y.1 + _ + 1
    ac_rfl
  · intro y
    simp [site,rel_apply]

end LSM.Block
