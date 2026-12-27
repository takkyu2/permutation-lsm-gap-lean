module

public import Perm.Transpositions

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

variable {I : Type} [Fintype I] [DecidableEq I]

variable {z : Wave I} {S : Finset I}

theorem sum_right (g : Sym I) (z : Wave I) : (∑ p, right g z p) = ∑ p, z p :=
  Equiv.sum_comp (Equiv.mulRight g) z

theorem erase_mass (S : Finset I) (i : I) (z : Wave I) :
    ∑ p, eraseSum S i z p = ((S.erase i)ᶜ.card : ℂ) * ∑ p, z p := by
  simp only [eraseSum,Finset.sum_apply]
  rw [Finset.sum_comm]
  simp only [sum_right,Finset.sum_const,nsmul_eq_mul]

theorem harmonic_ns (hh : harmonic S z) {i : I} (hi : i ∈ S) : NS z := by
  have ht := erase_mass S i z
  have hc : ((S.erase i)ᶜ.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (show (S.erase i)ᶜ.Nonempty from
      ⟨i,by simp⟩)).ne'
  rw [hh i hi] at ht
  simp only [Pi.zero_apply,Finset.sum_const_zero] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left hc

theorem single_harmonic {i : I} (hu : uses {i} z) (hn : NS z) : harmonic {i} z := by
  intro j hj
  obtain rfl := Finset.mem_singleton.mp hj
  have hv := use_erase hu j
  have ht := erase_mass {j} j z
  rw [show ∑ p, z p = 0 from hn,mul_zero] at ht
  by_contra hz
  have he := support_ne_empty ht hz hv
  simp at he

theorem ST_exchange (h : ST z) : exchanges z = Fintype.card I * sqMass z := by
  obtain ⟨hn,i,hu⟩ := h
  rw [split_exchange hu (single_harmonic hu hn)]
  simp [inside]

theorem Pair_ns (h : Pair z) : NS z := by
  obtain ⟨i,_,_,_,hh,_⟩ := h
  exact harmonic_ns hh (i := i) (by simp)

theorem Pair_exchange (h : Pair z) : exchanges z = 2 * ((Fintype.card I : ℝ) - 1) * sqMass z := by
  obtain ⟨i,j,hn,hu,hh,ht⟩ := h
  rw [split_exchange hu hh,inside_pair ht,Finset.card_pair hn]
  push_cast
  ring

theorem one_outside {k : I} (hh : harmonic S z) (hk : Sᶜ = {k}) {i : I} (hi : i ∈ S) :
    right (Equiv.swap i k) z = -z := by
  have ht := hh i hi
  have hn : i ∉ Sᶜ := by simpa using hi
  rw [hk] at hn
  have hfix : right (Equiv.swap i i) z = z := by
    funext p; rw [right,Equiv.swap_self,show Equiv.refl I = (1:Sym I) from rfl,mul_one]
  rw [eraseSum,erase_set,hk,Finset.sum_insert hn,Finset.sum_singleton,hfix] at ht
  exact eq_neg_of_add_eq_zero_right ht

theorem no_tie_last (hh : harmonic S z) (hz : z ≠ 0) (h2 : 2 ≤ S.card)
    (hl : S.card + 1 = Fintype.card I) : 0 < inside S z := by
  have he : Sᶜ.card = 1 := by rw [Finset.card_compl,← hl]; omega
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp he
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp h2
  have hi' : i ≠ k := by
    intro h; have : i ∈ Sᶜ := by rw [hk];simpa using h
    exact Finset.mem_compl.mp this hi
  have hj' : j ≠ k := by
    intro h; have : j ∈ Sᶜ := by rw [hk];simpa using h
    exact Finset.mem_compl.mp this hj
  by_contra! hh'
  have hv := inside_zero (le_antisymm hh' (inside_nn S z)) hi hj
  have hp := one_outside hh hk hi
  have hq := one_outside hh hk hj
  have heq := commute (Equiv.swap i k) j k
  rw [Equiv.swap_apply_of_ne_of_ne hij.symm hj',Equiv.swap_apply_right,Equiv.swap_comm j i] at heq
  have hv' : right (Equiv.swap i j) (right (Equiv.swap i k) z) =
      right (Equiv.swap i k) (right (Equiv.swap j k) z) := by
    funext p
    simp only [right,mul_assoc,heq]
  rw [hp,hq] at hv'
  have hr (g : Sym I) : right g (-z) = -right g z := rfl
  rw [hr,hr,hv,hp,neg_neg] at hv'
  exact hz (neg_eq_self.mp hv')

theorem higher_exchange (hz : z ≠ 0) (hu : uses S z) (hh : harmonic S z)
    (h2 : 2 ≤ S.card) (hlt : S.card < Fintype.card I) :
    2 * ((Fintype.card I:ℝ) - 1) * sqMass z ≤ exchanges z ∧
    (exchanges z ≤ 2 * ((Fintype.card I:ℝ) - 1) * sqMass z → Pair z) := by
  rw [split_exchange hu hh]
  have ha : (2:ℝ) ≤ S.card := by exact_mod_cast h2
  have hb : (S.card:ℝ) + 1 ≤ Fintype.card I := by exact_mod_cast hlt
  have hc : 2 * ((Fintype.card I:ℝ) - 1) ≤ (S.card:ℝ) * (Fintype.card I - S.card + 1) := by
    nlinarith
  have hd := mul_le_mul_of_nonneg_right hc (sqMass_nn z)
  have he := inside_nn S z
  refine ⟨hd.trans (le_add_of_nonneg_right he),fun ht => ?_⟩
  have hz' : inside S z = 0 := by linarith
  have hm : S.card = 2 := by
    by_contra hn
    have hm := lt_of_le_of_ne h2 (Ne.symm hn)
    by_cases h : S.card + 1 = Fintype.card I
    · exact (no_tie_last hh hz h2 h).ne hz'.symm
    have h1 : (2:ℝ) < S.card := by exact_mod_cast hm
    have h3 : (S.card:ℝ) + 1 < Fintype.card I := by
      exact_mod_cast (show S.card + 1 < Fintype.card I by omega)
    have h4 : 2 * ((Fintype.card I:ℝ) - 1) < (S.card:ℝ) * (Fintype.card I - S.card + 1) := by
      nlinarith
    linarith only [mul_lt_mul_of_pos_right h4 (positive_mass hz),ht,he]
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hm
  exact ⟨i,j,hij,hu,hh,inside_zero hz' (by simp) (by simp)⟩

end LSM.Ring
