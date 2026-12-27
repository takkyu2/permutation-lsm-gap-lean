module

public import Perm.FreeGas
public import Perm.RawGeometry

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function Relation

def linked (x y : X) := EqvGen (fun u v => ∃ d, step d u = v) x y

theorem place (x : X) (i : I) (a : Site) : linked x (update x i a) := by
  suffices ∀ n : ℕ, linked x (update x i (x i + n)) by
    simpa [ZMod.natCast_zmod_val] using this (a-x i).val
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero,add_zero,update_eq_self]
    exact EqvGen.refl _
  | succ n ih =>
    refine EqvGen.trans _ _ _ ih (EqvGen.rel _ _ ⟨(i,true),?_⟩)
    simp [step,add_assoc]

theorem connected (x y : X) : linked x y := by
  suffices ∀ S : Finset I, ∀ z : X, (∀ i ∉ S, x i = z i) → linked x z from
    this Finset.univ y (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z h
    rw [show z = x by exact funext fun i => (h i (by simp)).symm]
    exact EqvGen.refl _
  | @insert i S hi ih =>
    intro z h
    refine EqvGen.trans _ _ _ (ih (update z i (x i)) ?_) ?_
    · intro j hj
      by_cases he : j = i
      · subst j; simp
      rw [update_of_ne he]
      exact h j (by simp [he,hj])
    · simpa [linked] using place (update z i (x i)) i (z i)

/-- With both orientations present as separate edges, the edge weight is 1/2. -/
def graph (U : ℝ) : Raw.Hopping X (X × D) where
  u e := e.1
  v e := step e.2 e.1
  t _ := 1/2
  D x := U * hits x
  pos _ := by norm_num
  connected x y := by
    induction connected x y with
    | rel u v h => obtain ⟨d,rfl⟩ := h;exact EqvGen.rel _ _ ⟨(u,d),rfl,rfl⟩
    | refl => exact EqvGen.refl _
    | symm _ _ _ ih => exact EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih hj => exact EqvGen.trans _ _ _ ih hj

theorem graph_eq (U : ℝ) : Raw.energy (graph U) 0 0 = H U := by
  funext z
  simp only [Raw.energy,H,interaction,dot,adj,graph,Fintype.sum_prod_type,
    Pi.zero_apply,zero_mul,cis_zero,one_mul,show (2:ℝ)*(1/2) = 1 by norm_num,
    Finset.mul_sum,Complex.re_sum,mul_assoc]

theorem moves (U : ℝ) (h : Site) (s : G) : Raw.moves (graph U) 0 0 (frame h s) := by
  let r : Sym (X × D) :=
    Equiv.prodCongr (frame h s) (Equiv.prodCongr s.symm (Equiv.refl _))
  refine ⟨fun x => by simp only [graph,hits_frame],r,?_⟩
  rintro ⟨x,i,b⟩
  refine ⟨rfl,Or.inl ⟨rfl,?_,rfl⟩⟩
  change step (s.symm i,b) (frame h s x) = frame h s (step (i,b) x)
  funext j
  have he : s j = i ↔ j = s.symm i := by simpa using (s.injective.eq_iff (a := j) (b := s.symm i))
  simp only [step,update_apply,frame_val,he,add_assoc]
  split_ifs with hh <;> simp [*]

theorem ground (U : ℝ) :
    ∃ p : X → ℝ, (∀ x, 0 < p x) ∧ (∀ (s : G) x, p (x ∘ s) = p x) ∧
      (∀ (a : Site) (x : X), p (fun i => a + x i) = p x) ∧
      sqMass (Raw.amp p) = 1 ∧ H U (Raw.amp p) = baseEnergy U ∧
      (∀ z, H U z = baseEnergy U * sqMass z → ∃ c : ℂ, z = c • Raw.amp p) ∧
      ∀ z, baseEnergy U * sqMass z ≤ H U z := by
  obtain ⟨p,hp,hm,he,hs⟩ := Raw.perron (graph U)
  have hh (h s) := Raw.invariant hp hm hs (moves U h s)
  have hb : Raw.E₀ (graph U) = baseEnergy U := by rw [Raw.E₀,Raw.E,graph_eq,baseEnergy]
  rw [graph_eq,hb] at he
  refine ⟨p,hp,fun s x => ?_,fun a x => ?_,(Raw.amp_mass p).trans hm,he,?_,?_⟩
  · simpa only [frame_zero] using hh 0 s x
  · exact hh a 1 x
  · intro z hz
    apply Raw.simple _ hp hm hs
    rwa [graph_eq,hb]
  · intro z
    rw [← hb,← graph_eq]
    exact (Raw.least _ 0 0).1 z

end LSM.BH
