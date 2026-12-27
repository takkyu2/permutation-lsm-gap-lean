module

public import Perm.Split

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

variable {I : Type} [Fintype I] [DecidableEq I]

variable {z : Wave I} {a : ℝ}

theorem spectrum_action (g : Sym I) (h : spectrum a z) : spectrum a (right g z) := by
  intro p
  rw [show right g z p = z (p*g) from rfl,← h]
  symm
  refine Fintype.sum_equiv g _ _ fun i => Fintype.sum_equiv g _ _ fun j => ?_
  simp only [right,mul_assoc,commute]

theorem spectrum_ns (ha : a ≠ 0) (h : spectrum a z) : NS z := by
  have hh : ∑ p, lap z p = 0 := by
    unfold lap
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun _ _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun _ _ => by rw [Finset.sum_sub_distrib,sum_right,sub_self]
  unfold spectrum at h
  simp_rw [h,← Finset.mul_sum] at hh
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha))

theorem full_sector {P : Wave I → Prop} (hs : stable (sector P)) (ha : a ≠ 0)
    (hp : ∀ z, P z → spectrum a z)
    (h : ∀ z : Wave I, z ≠ 0 → NS z → spectrum a z → ∀ S : Finset I,
      1 ≤ S.card → S.card < Fintype.card I → uses S z → harmonic S z → P z) :
    z ∈ sector P ↔ spectrum a z := by
  let W := sector (spectrum (I := I) a)
  have wh (x) (hx : x ∈ W) : spectrum a x := span_spectrum (fun _ hy => hy) hx
  have wu : sector P ≤ W := fun _ hx => Submodule.subset_span (span_spectrum hp hx)
  refine ⟨span_spectrum hp,fun he => ?_⟩
  suffices W ≤ sector P from this (show z ∈ W from Submodule.subset_span he)
  refine exhaustive hs (span_stable fun g _ => spectrum_action g) wu ?_
  intro R hw hr hne
  have hn (x) (hx : x ∈ R) := spectrum_ns ha (wh x (hw hx))
  obtain ⟨x,hx,h0,_,S,h1,hu,hv,hh⟩ := minimal_support 1 0 1 R hr hn hne
  exact ⟨x,hx,h0,Submodule.subset_span (h x h0 (hn _ hx) (wh x (hw hx)) S h1 hu hv hh)⟩

theorem st_iff (hn : 4 ≤ Fintype.card I) : z ∈ sector ST ↔ spectrum (Fintype.card I) z := by
  have hc : (4:ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  refine full_sector stable_st (by linarith) ?_ ?_
  · rintro v ⟨hv,i,hu⟩
    simpa using spectrum_uses hu (single_harmonic hu hv) (by simp [inside])
  intro x hx hns he S h1 hu hv hh
  by_cases ht : S.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp ht
    exact ⟨hns,i,hv⟩
  have hl := (higher_exchange hx hv hh (by omega) hu).1
  rw [lap_energy he] at hl
  linarith only [le_of_mul_le_mul_right hl (positive_mass hx),hc]

theorem pair_iff (hn : 4 ≤ Fintype.card I) :
    z ∈ sector Pair ↔ spectrum (2 * ((Fintype.card I:ℝ) - 1)) z := by
  have hc : (4:ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  refine full_sector stable_pair (by linarith) ?_ ?_
  · rintro v ⟨i,j,hij,hu,hh,he⟩
    have hm := spectrum_uses hu hh (inside_pair he)
    rw [Finset.card_pair hij, Nat.cast_ofNat,show (Fintype.card I:ℝ) - 2 + 1 =
      Fintype.card I - 1 by ring] at hm
    exact hm
  intro x hx hns he S h1 hu hv hh
  by_cases ht : S.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp ht
    have hq := (lap_energy he).symm.trans (ST_exchange (show ST x from ⟨hns,i,hv⟩))
    linarith only [le_of_mul_le_mul_right hq.le (positive_mass hx),hc]
  exact (higher_exchange hx hv hh (by omega) hu).2 (lap_energy he).le

end LSM.Ring
