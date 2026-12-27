module

public import Perm.Particle

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Pure

open Function
variable {M L : ℕ} [NeZero L]

omit [NeZero L] in
theorem same (x y : X L) (h : density x = density y) :
    ∃ s, rel L s x = y := by
  let e : ∀ a, {i // y i = a} ≃ {i // x i = a} :=
    fun a => Fintype.equivOfCardEq (congrFun h.symm a)
  let s : Sym (Fin L) := Equiv.ofFiberEquiv e
  refine ⟨s.symm,?_⟩
  funext i
  exact (e (y i) ⟨i,rfl⟩).2

omit [NeZero L] in
theorem transport (s : Sym (Fin L)) (i : Fin L) (x : X L) :
    hop (s i) (rel L s x) = rel L s (hop i x) := by
  funext j
  change hop (s i) (rel L s x) j = hop i x (s.symm j)
  simp only [hop_apply,s.symm_apply_eq]
  rfl

omit [NeZero L] in
theorem motion (b : ZMod L) (i : Fin L) (x : X L) : hop i (move b x) = move b (hop i x) := by
  funext j
  change hop i (move b x) j = hop i x j + b
  rw [hop_apply,hop_apply]
  exact add_right_comm _ _ _

omit [NeZero L] in
theorem invariant {p : X L → ℝ} {U : Sym (X L)} {s : Sym (Fin L)}
    (hp : ∀ x, p (U x) = p x) (hs : ∀ i x, hop (s i) (U x) = U (hop i x)) (x : X L) :
    potential p (U x) = potential p x := by
  have hu (i : Fin L) : (hop (s i)).symm (U x) = U ((hop i).symm x) := by
    apply (hop (s i)).injective
    rw [Equiv.apply_symm_apply,hs,Equiv.apply_symm_apply]
  rw [potential,potential,hp]
  congr 1
  symm
  exact Fintype.sum_equiv s _ _ fun i => by rw [hs,hp,hu,hp]

theorem covariance {p : X L → ℝ} {U : Sym (X L)} {s : Sym (Fin L)}
    (hp : ∀ x, p (U x) = p x) (hs : ∀ i x, hop (s i) (U x) = U (hop i x))
    (i : Fin L) (a : ℝ) (z : X L → ℂ) :
    energy p i a (z ∘ U) = energy p (s i) a z := by
  unfold energy
  congr 1
  · exact Fintype.sum_equiv U _ _ fun x => by rw [invariant hp hs];rfl
  · refine Fintype.sum_equiv s _ _ fun j => Fintype.sum_equiv U _ _ fun x => ?_
    simp only [comp_apply,hs,s.injective.eq_iff]

theorem physical_symmetries (M : ℕ) (η : ℝ) (b : ZMod L) (x y : X L)
    (s : Sym (Fin L)) (i : Fin L) (a : ℝ) (z : X L → ℂ) :
    let p := ψ M η (L := L)
    (density x = density y → potential p x = potential p y) ∧
    potential p (move b x) = potential p x ∧
    energy p i a (z ∘ move b) = energy p i a z ∧
    energy p i a (z ∘ rel L s) = energy p (s i) a z := by
  let p := ψ M η (L := L)
  have hm (x : X L) : p (move b x) = p x := congrArg Real.sqrt (prob_move M η b x)
  have hr (s : Sym (Fin L)) (x : X L) : p (rel L s x) = p x := congrArg Real.sqrt (prob_rel M η s x)
  refine ⟨?_,invariant (s := 1) hm (motion b) x,covariance (s := 1) hm (motion b) i a z,
    covariance (hr s) (transport s) i a z⟩
  intro hd
  obtain ⟨g,rfl⟩ := same x y hd
  exact (invariant (hr g) (transport g) x).symm

end LSM.Pure
