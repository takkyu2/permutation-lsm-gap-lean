module

public import Perm.FreeBound

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function

open ZMod AddChar
def mode (i : I) (x : X) : ℂ := stdAddChar (x i)
def first : Vec := mode 0 - mode 1

theorem mode_adj (i : I) (x : X) :
    adj (mode i) x = ((8 - dispersion (k 5) : ℝ):ℂ) * mode i x := by
  have hneg : stdAddChar (-1:Site) = cis (-k 5) := by
    rw [show (-1:Site) = ((-1:ℤ):Site) by simp,ZMod.stdAddChar_coe,cis,k]
    push_cast
    congr 1
    ring
  have he (j : I) : (∑ b, mode i (step (j,b) x)) =
      2 * mode i x + if i = j then (2*(Real.cos (k 5):ℂ)-2)*mode i x else 0 := by
    by_cases h : i = j
    · subst j
      simp only [Fintype.sum_bool,mode,step,update_self,ite_true,Bool.false_eq_true,ite_false,
        map_add_eq_mul,Cyclic.char_one,hneg]
      linear_combination stdAddChar (x i) * cis_pair (k 5)
    · simp [mode,step,h,two_mul]
  rw [adj,Fintype.sum_prod_type]
  simp only [he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,I,Fintype.card_fin,
    nsmul_eq_mul,Fintype.sum_ite_eq,dispersion]
  push_cast
  ring

theorem free_mode : eig 2 first ∧ first ≠ 0 ∧
    H 0 first / sqMass first = -8 + dispersion (k 5) := by
  have h0 : first ≠ 0 := by
    intro h
    have he := congrFun h base
    have hh := ZMod.injective_stdAddChar (N := 5) (sub_eq_zero.mp he)
    exact (by decide : base 0 ≠ base 1) hh
  refine ⟨?_,h0,?_⟩
  · intro x
    simp only [K,Fin.sum_univ_six,first,Pi.sub_apply,mode,comp_apply]
    norm_num [tr,pairs,Equiv.swap_apply_def]
    ring
  · have hh : adj first = (8 - dispersion (k 5)) • first := by
      funext x
      rw [first,Pi.smul_apply,Pi.sub_apply,Complex.real_smul,mul_sub,← mode_adj,← mode_adj]
      simp [adj,Finset.sum_sub_distrib]
    rw [H,zero_mul,zero_sub,hh,dot_scale,dot_self,div_eq_iff (positive_mass h0).ne']
    ring

theorem free_order :
    lowest 0 = -8 + dispersion (k 5) ∧ level 0 2 = -8 + dispersion (k 5) := by
  obtain ⟨he,h0,hq⟩ := free_mode
  have hm := positive_mass h0
  have hs := eig_ns (by norm_num) he
  have aux {P : Vec → Prop} (hp : P first) (hn : ∀ z, P z → ns z) :
      bottom sqMass (H 0) P = -8 + dispersion (k 5) := by
    apply le_antisymm
    · refine csInf_le ⟨-8 + dispersion (k 5),?_⟩ ⟨first,hp,hm,hq⟩
      rintro _ ⟨y,hy,hw,rfl⟩
      exact (le_div_iff₀ hw).mpr (free_lower (hn _ hy))
    · exact lower ⟨first,hp,hm⟩ fun z hz _ => free_lower (hn z hz)
  exact ⟨aux hs (fun _ hz => hz),aux he (fun _ => eig_ns (by norm_num))⟩

end LSM.BH
