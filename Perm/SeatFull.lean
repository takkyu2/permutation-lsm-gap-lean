module

public import Perm.UniformFull
public import Perm.Counter

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Seat

variable {N L : ℕ} [NeZero N] [NeZero L]

omit [NeZero L] in
theorem intrinsic (i : ZMod N) (z : Vec N L) : tag i z ↔ Gtag (action N L) i z := by
  rw [tag_iff]
  have ht (x : Space N L) : ∑ s, z (action N L s x) = ∑ s, z (rel s x) :=
    Equiv.sum_comp (Equiv.inv (P N)) (fun s => z (rel s x))
  have h0 : (Fintype.card (P N):ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨?_,fun s hs => funext (h' s⁻¹ (by rw [← hs];exact (s.symm_apply_apply i).trans hs.symm))⟩
    funext x
    simp only [mean,Finset.sum_apply,Pi.smul_apply,Function.comp_apply,ht,h x,smul_zero,
      Pi.zero_apply]
  · rintro ⟨h,h'⟩
    constructor
    · intro x
      have e := congrFun h x
      simp only [mean,Finset.sum_apply,Pi.smul_apply,Function.comp_apply,ht,
        smul_eq_mul,Pi.zero_apply] at e
      exact (mul_eq_zero.mp e).resolve_left (inv_ne_zero h0)
    · intro s hs x
      have e := congrFun (h' s⁻¹ (by rw [← hs];exact (s.symm_apply_apply i).trans hs.symm)) x
      change z (rel (s⁻¹)⁻¹ x) = z x at e
      rwa [inv_inv] at e

abbrev Steps (N L : ℕ) := (Fin (N-1) × Space N L) ⊕ Space N L
def src : Steps N L → Space N L := Sum.elim Prod.snd id
def dst : Steps N L → Space N L := Sum.elim (fun e => slide e.1.val e.2) shift
def rates (J v : ℝ) : Steps N L → ℝ := Sum.elim (fun _ => J/2) (fun _ => v)

theorem kinetic (i : ZMod N) (J v : ℝ) (z : Vec N L) :
    H i J v 0 z = ∑ e, rates J v e * ‖z (dst e) - z (src e)‖^2 := by
  simp only [H,rotation,exchange,Fintype.sum_sum_type,src,dst,rates,Sum.elim_inl,
    Sum.elim_inr,Fintype.sum_prod_type (α₁ := Fin (N-1)),cis_zero,zero_mul,one_mul,id_eq,← Finset.mul_sum]
  have hh := Finset.sum_fin_eq_sum_range (n := N-1) (fun a : Fin (N-1) =>
    ∑ x, ‖z (slide a.val x) - z x‖^2)
  rw [hh]
  have he : (∑ j ∈ Finset.range (N-1), if _h : j < N-1 then
      ∑ x, ‖z (slide j x) - z x‖^2 else (0:ℝ)) =
      ∑ j ∈ Finset.range (N-1), ∑ x, ‖z (slide j x) - z x‖^2 :=
    Finset.sum_congr rfl fun _ hj => dite_eq_left (Finset.mem_range.mp hj)
  rw [he]
  ring

theorem full_gap (hn : 1 < N) (L : ℕ) [NeZero L] (i : ZMod N)
    {J v : ℝ} (hj : 0 ≤ J) (hv : 0 ≤ v) :
    gap L i J v = bottom sqMass (H i J v 0) (Raw.full (action N L)) := by
  obtain ⟨h,h0,_⟩ := Path.path_mode hn
  let y : ZMod L → ZMod N → ℂ := fun _ => Path.mode N
  have ht : tag i (lift i y) := (tag_lift i _).mpr ⟨y,rfl,fun _ => h⟩
  have hw : 0 < sqMass (lift i y) := by
    rw [lift_sq]
    exact mul_pos (mult_pos N) (Finset.sum_pos (fun _ _ => positive_mass h0)
      Finset.univ_nonempty)
  have he : tag (L := L) i = Gtag (action N L) i :=
    funext fun z => propext (intrinsic i z)
  rw [gap,he]
  refine Raw.uniform_full zero_lt_one (fun _ => (one_mul _).symm)
    src dst (rates J v) ?_ (kinetic i J v) ?_ (by rwa [ZMod.card]) i
    ⟨_,(intrinsic i _).mp ht,by intro h0;rw [h0] at hw;simp [sqMass] at hw⟩
  · rintro (e|e)
    · exact div_nonneg hj (by norm_num : (0:ℝ) ≤ 2)
    · exact hv
  · intro s z
    have hu := (symmetries i J v 0 z s⁻¹).2
    change H i J v 0 (z ∘ rel s⁻¹) = _
    simpa only [H,exchange,zero_mul] using hu

end LSM.Seat
