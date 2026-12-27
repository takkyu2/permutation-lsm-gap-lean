module

public import Perm.Casimir

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

variable {I : Type} [Fintype I] [DecidableEq I]

def complement (I : Type) [Fintype I] [DecidableEq I] : Submodule ℂ (Wave I) where
  carrier := {z | NS z}
  zero_mem' := by simp [NS]
  add_mem' := by
    intro x y hx hy
    change NS x at hx
    change NS y at hy
    change NS (x+y)
    simp only [NS,Pi.add_apply,Finset.sum_add_distrib] at *
    exact add_eq_zero_iff_eq_neg.mpr (by rw [hx,hy,neg_zero])
  smul_mem' := by
    intro a z hz
    change NS z at hz
    change NS (a • z)
    unfold NS at *
    rw [show (∑ p, (a • z) p) = a * ∑ p, z p by simp [Finset.mul_sum],hz,mul_zero]

theorem complement_stable (I : Type) [Fintype I] [DecidableEq I] : stable (complement I) :=
  fun g z h => (sum_right g z).trans h

theorem H_nonneg (c : Sym I) {J ε : ℝ} (hj : 0 ≤ J) (he : 0 ≤ ε)
    (z : Wave I) : 0 ≤ H c J ε z := by
  unfold H cycle exchanges
  exact add_nonneg (mul_nonneg hj (sqMass_nn _)) (mul_nonneg he
    (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => bond_nn _ _ _)
      (by norm_num)))

variable {N : ℕ} [NeZero N] {J ε : ℝ} {z : Wave (ZMod N)}

theorem span_orbit (hz : z ∈ sector ST) (p : Config N) :
    ∑ r, orbit z p r = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact orbit_zero hx p
  | zero => simp [orbit]
  | add x y _ _ hx hy =>
    simp only [orbit,Pi.add_apply,Finset.sum_add_distrib] at *
    rw [hx,hy,add_zero]
  | smul a x _ hx =>
    simp only [orbit,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum] at *
    rw [hx,mul_zero]

theorem span_bound (hj : 0 < J) (ε : ℝ) (hz : z ∈ sector ST) :
    level₁ N J ε * sqMass z ≤ H (rotation N) J ε z := by
  have ht := Finset.sum_le_sum (s := Finset.univ) fun p _ =>
    Cyclic.poincare (orbit z p) (span_orbit hz p)
  rw [← Finset.mul_sum,orbit_sum,orbit_cost,mul_left_comm] at ht
  have hv := le_of_mul_le_mul_left ht (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N) : (0:ℝ)<N)
  rw [H,st_span hz,ZMod.card,level₁]
  linarith only [mul_le_mul_of_nonneg_left hv hj.le]

theorem one_bottom (hn : 4 ≤ N) (hj : 0 < J) (he : 0 < ε) :
    floorAt N J ε (fun v => v ∈ sector ST) = level₁ N J ε := by
  obtain ⟨ht,hz,hc⟩ := one_wave (show 1 < N by omega) 0
  have hs : magnon (0 : ZMod N) ∈ sector ST := Submodule.subset_span ht
  have hw := positive_mass hz
  apply le_antisymm
  · refine (trial (W := sqMass) (P := fun z => z ∈ sector ST)
      (H_nonneg (rotation N) hj.le he.le) hs hw).trans ?_
    apply (div_le_iff₀ hw).mpr
    rw [H,ST_exchange ht,ZMod.card,hc,level₁]
    exact le_of_eq (by ring)
  · exact lower ⟨_,hs,hw⟩ fun _ hz _ => span_bound hj ε hz

theorem pair_bottom (hn : 4 ≤ N) (hj : 0 < J) (he : 0 < ε) :
    floorAt N J ε (fun v => v ∈ sector Pair) = level₂ N ε := by
  obtain ⟨z,ht,hz,hc⟩ := two_wave hn
  have hs : z ∈ sector Pair := Submodule.subset_span ht
  have hw := positive_mass hz
  apply le_antisymm
  · refine (trial (W := sqMass) (P := fun z => z ∈ sector Pair)
      (H_nonneg (rotation N) hj.le he.le) hs hw).trans ?_
    apply (div_le_iff₀ hw).mpr
    rw [H,Pair_exchange ht,ZMod.card,hc,level₂]
    exact le_of_eq (by ring)
  · refine lower ⟨_,hs,hw⟩ ?_
    intro y hy _
    rw [H,pair_span hy,ZMod.card,level₂]
    linarith only [mul_nonneg hj.le (show 0 ≤ cycle (rotation N) y from sqMass_nn _)]

theorem dichotomy (hj : 0 < J) (he : 0 < ε) (W : Submodule ℂ (Wave (ZMod N)))
    (hs : stable W) (hn : ∀ z ∈ W, NS z) (hw : ∃ x ∈ W, x ≠ 0) :
    let e := floorAt N J ε (fun v => v ∈ W)
    (level₁ N J ε ≤ e ∧ ∃ x ∈ W, x ≠ 0 ∧ ST x) ∨
    (level₂ N ε ≤ e ∧ (e ≤ level₂ N ε → ∃ x ∈ W, x ≠ 0 ∧ Pair x)) := by
  let e := floorAt N J ε (fun v => v ∈ W)
  obtain ⟨x,hx,h0,hf,S,h1,hu,hv,hh⟩ := minimal_support (rotation N) J ε W hs hn hw
  change H (rotation N) J ε x = e * sqMass x at hf
  have hm := positive_mass h0
  by_cases ht : S.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp ht
    have hs' : ST x := ⟨hn _ hx,i,hv⟩
    left
    exact ⟨le_of_mul_le_mul_right ((span_bound hj ε
      (show x ∈ sector ST from Submodule.subset_span hs')).trans hf.le) hm,x,hx,h0,hs'⟩
  · have hr := higher_exchange h0 hv hh (by omega) hu
    rw [ZMod.card] at hr
    have hc : 0 ≤ J * cycle (rotation N) x := mul_nonneg hj.le (sqMass_nn _)
    rw [H] at hf
    right
    constructor
    · apply le_of_mul_le_mul_right _ hm
      change level₂ N ε * sqMass x ≤ e * sqMass x
      rw [level₂]
      linarith only [hf,hc,mul_le_mul_of_nonneg_left hr.1 he.le]
    · intro ht'
      change e ≤ level₂ N ε at ht'
      rw [level₂] at ht'
      refine ⟨x,hx,h0,hr.2 ?_⟩
      apply le_of_mul_le_mul_left _ he
      linarith only [hf,hc,mul_le_mul_of_nonneg_right ht' hm.le]

theorem ns_bottom (hn : 4 ≤ N) (hj : 0 < J) (he : 0 < ε) :
    floorAt N J ε NS = min (level₁ N J ε) (level₂ N ε) := by
  obtain ⟨ht,hz,hc⟩ := one_wave (show 1 < N by omega) 0
  have hw := positive_mass hz
  apply le_antisymm
  · apply le_min
    · refine (trial (W := sqMass) (P := NS)
        (H_nonneg (rotation N) hj.le he.le) ht.1 hw).trans ?_
      apply (div_le_iff₀ hw).mpr
      rw [H,ST_exchange ht,ZMod.card,hc,level₁]
      exact le_of_eq (by ring)
    · obtain ⟨y,hy,h0,hyc⟩ := two_wave hn
      refine (trial (W := sqMass) (P := NS)
        (H_nonneg (rotation N) hj.le he.le) (Pair_ns hy) (positive_mass h0)).trans ?_
      apply (div_le_iff₀ (positive_mass h0)).mpr
      rw [H,Pair_exchange hy,ZMod.card,hyc,level₂]
      exact le_of_eq (by ring)
  · rcases dichotomy hj he (complement (ZMod N)) (complement_stable _)
      (fun _ h => h) ⟨_,ht.1,hz⟩ with ha|hb
    · exact (min_le_left _ _).trans ha.1
    · exact (min_le_right _ _).trans hb.1

theorem exclude_other (hj : 0 < J) (he : 0 < ε) (W : Submodule ℂ (Wave (ZMod N)))
    (hs : stable W) (hn : ∀ z ∈ W, NS z) (hw : ∃ x ∈ W, x ≠ 0)
    (ho : ∀ z ∈ W, z ≠ 0 → ¬ ST z ∧ ¬ Pair z) :
    level₂ N ε < floorAt N J ε (fun v => v ∈ W) := by
  rcases dichotomy hj he W hs hn hw with ha|hb
  · obtain ⟨z,hz,h0,ht⟩ := ha.2
    exact ((ho _ hz h0).1 ht).elim
  · by_contra! h
    obtain ⟨z,hz,h0,ht⟩ := hb.2 h
    exact (ho _ hz h0).2 ht

theorem ordering (hn : 4 ≤ N) (hj : 0 < J) (he : 0 < ε) :
    floorAt N J ε (fun v => v ∈ sector ST) = level₁ N J ε ∧
    floorAt N J ε (fun v => v ∈ sector Pair) = level₂ N ε ∧
    floorAt N J ε NS = min (level₁ N J ε) (level₂ N ε) ∧
    (level₁ N J ε < level₂ N ε ↔ J * dispersion (k N) < ((N:ℝ)-2) * ε) ∧
    (level₁ N J ε = level₂ N ε ↔ J * dispersion (k N) = ((N:ℝ)-2) * ε) ∧
    (level₂ N ε < level₁ N J ε ↔ ((N:ℝ)-2) * ε < J * dispersion (k N)) := by
  refine ⟨one_bottom hn hj he,pair_bottom hn hj he,ns_bottom hn hj he,?_,?_,?_⟩ <;>
    unfold level₁ level₂ <;> constructor <;> intro h <;> linarith

theorem four_sites :
    floorAt 4 3 1 (fun v => v ∈ sector ST) = 10 ∧
    floorAt 4 3 1 (fun v => v ∈ sector Pair) = 6 ∧
    floorAt 4 3 1 NS = 6 ∧ floorAt 4 (1/2) 1 NS = 5 ∧ floorAt 4 1 1 NS = 6 := by
  have hk : k 4 = Real.pi / 2 := by unfold k; norm_num; ring
  rw [one_bottom (by decide) (by norm_num) (by norm_num),
    pair_bottom (by decide) (by norm_num) (by norm_num),
    ns_bottom (by decide) (by norm_num) (by norm_num),
    ns_bottom (by decide) (by norm_num) (by norm_num),
    ns_bottom (by decide) (by norm_num) (by norm_num)]
  norm_num [level₁,level₂,dispersion,hk,Real.cos_pi_div_two]

end LSM.Ring
