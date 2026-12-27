module

public import Perm.RawGeometry

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Raw

variable {V A : Type} [Fintype V] [Fintype A] [Nonempty V]

variable {I : Type} {H : Hopping V A} {d : A → ℝ} {L : ℕ}
  {R : Relabel I V} {T : Sym V} {C : Finset I} {x : I → V → ℝ}

theorem periodic (hL : 0 < L) (l : ℕ) : cis (k L * l) = 1 ↔ L ∣ l := by
  constructor
  · intro h
    have he := phase_distance (k L*l)
    rw [h,sub_self,norm_zero] at he
    obtain ⟨m,hm⟩ := (Real.cos_eq_one_iff _).mp
      (show Real.cos (k L * l) = 1 by linarith)
    have hp := Real.pi_pos
    have hn : (L:ℝ) ≠ 0 := by positivity
    have hh : (l:ℝ) = L * m := by
      unfold k at hm
      field_simp at hm
      linarith
    exact Int.natCast_dvd_natCast.mp ⟨m,by exact_mod_cast hh⟩
  · rintro ⟨n,rfl⟩
    rw [Nat.cast_mul,mul_comm (L:ℝ)]
    simpa using period L hL (n:ℤ)

def colors (R : Relabel I V) (T : Sym V) (C : Finset I) (q : ℝ) :
    Submodule ℂ (V → ℂ) where
  carrier := {z | twoColor R T C q z}
  zero_mem' := by simp [twoColor]
  add_mem' := by
    intro z y hz hy
    change twoColor R T C q z at hz
    change twoColor R T C q y at hy
    exact ⟨fun s h i => by simp [hz.1 s h,hy.1 s h],
      fun i => by simp [hz.2,hy.2,mul_add]⟩
  smul_mem' := by
    intro c z hz
    change twoColor R T C q z at hz
    exact ⟨fun s h i => by simp [hz.1 s h],fun i => by simp [hz.2,mul_left_comm]⟩

omit [Fintype V] [Nonempty V] in
theorem all_boson [Fintype I] (R : Relabel I V) (T : Sym V) (q : ℝ) (z : V → ℂ) :
    twoColor R T Finset.univ q z ↔
    (∀ s i, z (R s i) = z i) ∧ ∀ i, z (T i) = cis q * z i :=
  ⟨fun h => ⟨fun s => h.1 s (by simp [color]),h.2⟩,fun h => symmetric_included h.1 h.2⟩

theorem positive_color (h : Winding H d L R T C x) (hn : ¬L ∣ C.card) :
    0 < energyGap H (twoColor R T C (k L * C.card)) := by
  obtain ⟨p,hp,hm,_,hs⟩ := perron H
  let G := network H p hp hm
  have ht : Torus G d L R T C x := ⟨h.size,h.label,h.step,h.compatible,
    fun s => carry hp hm hs (h.relabel s),carry hp hm hs h.translate,
    fun s h' => carry hp hm hs (h.inside s h'),h.winding⟩
  obtain ⟨f,_,ha,hc,_⟩ := tangent_exact G d
  let q := k L * C.card
  let y := wave (k L) (coord C x) f
  have hw : y ∈ colors R T C q := winding_wave ht ha hc
  have hy : y ≠ 0 := by
    intro he
    have hh := wave_mass G (k L) (coord C x) f
    change mass G y = 1 at hh
    simp [he,mass] at hh
  obtain ⟨z,hz,h0,he,_⟩ := least_attains (colors R T C q)
    (energy_cont H 0 0) (energy_scale H 0 0) ⟨y,hw,hy⟩
  change twoColor R T C q z at hz
  change energy H 0 0 z = bottom sqMass (energy H 0 0) (twoColor R T C q) * sqMass z at he
  apply sub_pos.mpr
  apply lt_of_mul_lt_mul_right _ (sqMass_nn z)
  rw [← he]
  apply lt_of_le_of_ne ((least H 0 0).1 z)
  intro heq
  obtain ⟨c,rfl⟩ := simple H hp hm hs z heq.symm
  apply h0
  funext i
  have hi := hz.2 i
  simp only [Pi.smul_apply,smul_eq_mul,amp,invariant hp hm hs h.translate] at hi
  exact (mul_eq_zero.mp (show (cis q - 1) * (c * (p i:ℂ)) = 0 by
    rw [sub_mul,one_mul,← hi,sub_self])).resolve_left (sub_ne_zero.mpr
      (mt (periodic h.size C.card).mp hn))

theorem scope (h : Winding H d L R T C x) :
    ContDiffAt ℝ 2 (E H d) 0 ∧
    energyGap H (twoColor R T C (k L * C.card)) ≤ k L ^ 2 * bend H d / 2 ∧
    (L ∣ C.card → energyGap H (twoColor R T C (k L * C.card)) = 0) ∧
    (¬L ∣ C.card → 0 < energyGap H (twoColor R T C (k L * C.card))) :=
  ⟨(winding h).1,(winding h).2,fun hd => zero_momentum h ((periodic h.size _).mpr hd),
    positive_color h⟩

end LSM.Raw
