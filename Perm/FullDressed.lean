module

public import Perm.RawDressed
public import Perm.Transfer

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Raw

variable {V A : Type} [Fintype V] [Fintype A] [Nonempty V]

variable {I : Type} [Fintype I] [DecidableEq I]
variable {H : Hopping V A} {R : Relabel I V} {L : ℕ} {x : I → V → ℝ} {d : I → A → ℝ}

theorem dressed_complete (h : Tagged H R L x d) (hn : 1 < Fintype.card I) :
    ∃ p f, (∀ v, 0 < p v) ∧ sqMass (amp p) = 1 ∧ energy H 0 0 (amp p) = E₀ H ∧
      (∀ s v, p (R s v) = p v) ∧ (∀ (s : Sym I) i v, f (s i) (R s v) = f i v) ∧
      ∀ i, (∑ v, p v^2 * f i v) = 0 ∧ follows H p (d i) (f i) ∧
        bend H (d i) = 2 * price H p (d i) (f i) ∧
        Q (labels R) i (pack (lift p (waves L x f i))) = pack (lift p (active (waves L x f) i)) ∧
        Gtag R i (lift p (active (waves L x f) i)) ∧
        sqMass (lift p (active (waves L x f) i)) = weight L x p f ∧
        weight L x p f * energyGap H (full R) ≤ k L ^ 2 * bend H (d i) / 2 ∧
        max 0 (Real.sqrt (weight L x p 0) - |k L| * Real.sqrt (metric p (f i))) ≤
          Real.sqrt (weight L x p f) ∧
        max 0 (Real.sqrt (weight L x p 0) - |k L| * Real.sqrt (metric p (centered f i))) ≤
          Real.sqrt (weight L x p f) := by
  let _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨p,f,hp,hm,he,hp',hf,ha⟩ := dressed h
  have hw : ensemble R (waves L x f) := by
    intro s i
    funext v
    simp only [waves,wave,Function.comp_apply,h.label,hf]
  refine ⟨p,f,hp,hm,he,hp',hf,fun i => ?_⟩
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := ha i
  refine ⟨h1,h2,h3,dressed_projection p _ hw hp' i,h4,h5,?_,h7⟩
  by_cases hz : weight L x p f = 0
  · simpa only [hz,zero_mul] using h6
  have hu : lift p (active (waves L x f) i) ≠ 0 := by
    intro ht
    rw [ht,sqMass_zero] at h5
    exact hz h5.symm
  rwa [← full_bottom (fun s => ignore_twist (h.invariant s i)) hn i ⟨_,h4,hu⟩]

end LSM.Raw
