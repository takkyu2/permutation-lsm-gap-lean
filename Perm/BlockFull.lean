module

public import Perm.UniformFull
public import Perm.AllDensity

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Block

variable {N M : ℕ} [NeZero M] {t v : ℝ} (ht : 0 < t) (hv : 0 < v)
include ht hv

theorem stronger (hn : 1 < N) (hm : 1 < M) (i : Fin N) :
    gap0 M t v i = bottom mass0 (form0 t v i 0) (Raw.full (rel N M)) ∧
    ∀ z : X N M → ℂ, (mean fun s => z ∘ rel N M s) = 0 →
      t * dispersion (k (M+M)) * mass0 z ≤ form0 t v i 0 z := by
  constructor
  · have hp := volume_pos N M
    refine Raw.uniform_full (B := form0 t v i 0) (W := mass0) (one_div_pos.mpr hp)
      (fun _ => by simp only [mass0,← Finset.mul_sum,sqMass]) start stop
      (fun e => rate t v e / volume N M) ?_ ?_ ?_ (by rwa [Fintype.card_fin]) i
      (sector_ne hn hm i)
    · intro e;exact ((graph N hm ht hv).wpos e).le
    · intro z;simp only [form0,zero_mul,cis_zero,one_mul]
    · intro s z
      rw [(symmetry (M := M) (t := t) (v := v) i s 0 z).2.1]
      simp only [form0,zero_mul]
  · intro z hz
    change _ ≤ form (graph N hm ht hv) (disp i) 0 z
    rw [form_zero]
    exact bound_all ht hv hm z hz

end LSM.Block
