module

public import Perm.Approx
public import Perm.Fourier

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Bath

open Function ZMod AddChar
variable {I F : Type} [Fintype I] [DecidableEq I] {L : ℕ} [NeZero L]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem label_apply (s : Sym I) (z : Ket I L F) (x : X I L) :
    (labels I L F).R s z x = z (x ∘ s) := rfl

theorem phase_apply (i : I) (z : Ket I L F) (x : X I L) :
    phase i z x = stdAddChar (x i) • z x := rfl

theorem hop_apply (i : I) (t : ℝ) (a : ZMod L) (z : Ket I L F) (x : X I L) :
    hop t a i z x = (t:ℂ) • z (shift i a x) := rfl

theorem onsite_apply (W : Coupling L F) (z : Ket I L F) (x : X I L) :
    onsite W z x = W (density x) (z x) := rfl

theorem ham_apply (W : Coupling L F) (t : ℝ) (z : Ket I L F) :
    ham W t z = onsite W z - ∑ i, (hop t 1 i z + hop t (-1) i z) := by
  simp only [ham,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.add_apply]

end LSM.Bath
