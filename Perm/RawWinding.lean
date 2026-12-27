module

public import Perm.RawSym

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Raw

variable {V A : Type} [Fintype V] [Fintype A] [Nonempty V]

variable {I : Type} (H : Hopping V A)

variable {H} {d : A → ℝ} {L : ℕ} {R : Relabel I V} {T : Sym V} {C : Finset I}
variable {x : I → V → ℝ}

theorem winding (h : Winding H d L R T C x) :
    ContDiffAt ℝ 2 (E H d) 0 ∧
    energyGap H (twoColor R T C (k L * C.card)) ≤ k L ^ 2 * bend H d / 2 := by
  obtain ⟨p,hp,hm,_,hs⟩ := perron H
  let G := network H p hp hm
  have ht : Torus G d L R T C x := ⟨h.size,h.label,h.step,h.compatible,
    fun s => carry hp hm hs (h.relabel s),carry hp hm hs h.translate,
    fun s h' => carry hp hm hs (h.inside s h'),h.winding⟩
  obtain ⟨f,_,ha,hc,_⟩ := tangent_exact G d
  let y := wave (k L) (coord C x) f
  have hw : twoColor R T C (k L * C.card) y := winding_wave ht ha hc
  have he : twoColor R T C (k L * C.card) (lift p y) := by
    refine ⟨fun s h' v => ?_,fun v => ?_⟩
    · rw [lift,lift,invariant hp hm hs (h.relabel s),hw.1 s h']
    · rw [lift,lift,invariant hp hm hs h.translate,hw.2]; ring
  have hb := gap_trial H hp hm hs y he (by simp [y,wave_mass])
  rw [show mass (network H p hp hm) y = 1 from wave_mass _ _ _ _,mul_one] at hb
  refine ⟨physical_smooth H hp hm hs d,(hb.trans (wave_energy h.size ht.winding f)).trans ?_⟩
  rw [bend_eq H hp hm hs,show curvature (network H p hp hm) d = _ from hc]
  exact le_of_eq (by ring)

theorem zero_momentum (h : Winding H d L R T C x) (hz : cis (k L * C.card) = 1) :
    energyGap H (twoColor R T C (k L * C.card)) = 0 := by
  obtain ⟨p,hp,hm,he,hs⟩ := perron H
  have hi : twoColor R T C (k L * C.card) (amp p) := by
    apply symmetric_included
    · intro s v
      rw [amp,amp,invariant hp hm hs (h.relabel s)]
    · intro v
      rw [amp,amp,invariant hp hm hs h.translate,hz,one_mul]
  have hn : sqMass (amp p) = 1 := by rw [amp_mass,hm]
  have hpos : 0 < sqMass (amp p) := by rw [hn]; norm_num
  apply sub_eq_zero.mpr
  refine le_antisymm ((bottom_trial H 0 0 hi hpos).trans (by rw [hn,div_one,he])) ?_
  exact lower ⟨_,hi,hpos⟩ fun z _ _ => (least H 0 0).1 z

end LSM.Raw
