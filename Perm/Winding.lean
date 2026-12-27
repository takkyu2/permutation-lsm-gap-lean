module

public import Perm.Motion

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM

variable {V A : Type} [Fintype V] [Fintype A]
variable (G : Net V A) (d : A → ℝ)

variable {I : Type}

/-- Coordinates have real lifts. The chosen displacement is the total of
the tagged color. All physical transitions have their own lift. -/
structure Torus (L : ℕ) (R : Relabel I V) (T : Sym V) (C : Finset I)
    (x : I → V → ℝ) : Prop where
  size : 0 < L
  label : ∀ (s : Sym I) i z, x (s i) (R s z) = x i z
  step : ∀ i z, ∃ m : ℤ, x i (T z) = x i z + 1 + m * (L:ℝ)
  compatible : ∀ s z, R s (T z) = T (R s z)
  relabel : ∀ s, carries G (fun _ => 0) (fun _ => 0) (R s)
  translate : carries G d d T
  inside : ∀ s, color C s → carries G d d (R s)
  winding : lifted G d L (coord C x)

variable {G d} {L : ℕ} {R : Relabel I V} {T : Sym V} {C : Finset I} {x : I → V → ℝ}

theorem shift_coord (h : Torus G d L R T C x) (v : V) :
    ∃ m : ℤ, coord C x (T v) = coord C x v + C.card + m * (L:ℝ) := by
  choose m hm using fun i => h.step i v
  refine ⟨∑ i ∈ C, m i,?_⟩
  simp only [coord,hm,Finset.sum_add_distrib,Finset.sum_const, nsmul_eq_mul, mul_one,
    Int.cast_sum,← Finset.sum_mul]

theorem perm_coord (h : Torus G d L R T C x) {s : Sym I} (hs : color C s) (v : V) :
    coord C x (R s v) = coord C x v := by
  symm
  apply Finset.sum_bij' (fun i _ => s i) (fun i _ => s.symm i)
  · exact fun i hi => (hs i).mpr hi
  · intro i hi
    exact (hs _).mp (by simpa using hi)
  · exact fun i _ => s.symm_apply_apply i
  · exact fun i _ => s.apply_symm_apply i
  · exact fun i _ => (h.label s i v).symm

theorem winding_wave (h : Torus G d L R T C x)
    {f : V → ℝ} (ha : anchored G f) (hc : curvature G d = 2 * cost G d f) :
    twoColor R T C (k L * C.card) (wave (k L) (coord C x) f) := by
  constructor
  · intro s hs v
    have hr := (corrector_move (h.inside s hs) ha ha hc hc).1 v
    rw [wave,wave,hr,perm_coord h hs]
  · intro v
    obtain ⟨m,hm⟩ := shift_coord h v
    have hr := (corrector_move h.translate ha ha hc hc).1 v
    rw [wave,wave,hr,hm, show k L * (coord C x v + C.card + m * (L:ℝ) + f v) =
        k L * C.card + k L * (coord C x v + f v) + k L * (m * (L:ℝ)) by ring,
      cis_add,period _ h.size,mul_one,cis_add]

theorem winding_bound (h : Torus G d L R T C x) :
    bottom (mass G) (plain G) (twoColor R T C (k L * C.card)) ≤
    k L ^ 2 * curvature G d / 2 := by
  obtain ⟨f,_,ha,hc,_⟩ := tangent_exact G d
  have hb := trial (W := mass G) (plain_nn G) (winding_wave h ha hc) (by simp [wave_mass])
  rw [wave_mass,div_one] at hb
  refine (hb.trans (wave_energy h.size h.winding f)).trans ?_
  rw [hc]
  exact le_of_eq (by ring)

omit [Fintype V] in
theorem symmetric_included {p : ℝ} {z : V → ℂ}
    (hs : ∀ s v, z (R s v) = z v) (ht : ∀ v, z (T v) = cis p * z v) :
    twoColor R T C p z := ⟨fun s _ => hs s,ht⟩

theorem trivial_momentum (G : Net V A) (R : Relabel I V) (T : Sym V)
    (C : Finset I) (p : ℝ) (h : cis p = 1) :
    bottom (mass G) (plain G) (twoColor R T C p) = 0 := by
  have ht : twoColor R T C p 1 :=
    symmetric_included (fun _ _ => rfl) (fun _ => by simp [h])
  apply le_antisymm
  · simpa [plain] using trial (W := mass G) (plain_nn G) ht (by simp)
  · apply lower ⟨1,ht,by simp⟩
    intro z _ _
    simpa using plain_nn G z

theorem nonzero_momentum {p : ℝ} {z : V → ℂ}
    (h : twoColor R T C p z) (ht : ∀ i, G.μ (T i) = G.μ i) (hne : cis p ≠ 1) :
    expect G z = 0 := by
  have he : expect G z = cis p * expect G z := by
    unfold expect
    conv_lhs => rw [← Equiv.sum_comp T (fun i => (G.μ i : ℂ) * z i)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [ht,h.2]; ring
  exact (mul_eq_zero.mp (show (cis p - 1) * expect G z = 0 by
    rw [sub_mul,one_mul,← he,sub_self])).resolve_left (sub_ne_zero.mpr hne)

end LSM
