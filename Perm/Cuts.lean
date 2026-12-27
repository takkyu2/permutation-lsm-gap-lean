module

public import Perm.ArcGap

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Pure

open Function
variable {M L : ℕ} [NeZero L]

def near (M : ℕ) (a b : ZMod L) :=
  (a-b).val + M < L ∨ (b-a).val + M < L
def arc (M : ℕ) (a : ZMod L) := Finset.univ.filter fun t => (t-a).val < M

theorem arc_size (h : M ≤ L) (a : ZMod L) : (arc M a).card = M := by
  have hh : arc M a = (Finset.range M).image fun r : ℕ => a + (r:ZMod L) := by
    ext x
    simp only [arc,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Finset.mem_range]
    constructor
    · intro hx
      exact ⟨(x-a).val,hx,by rw [ZMod.natCast_zmod_val,add_sub_cancel]⟩
    · rintro ⟨r,hr,rfl⟩
      rw [add_sub_cancel_left,ZMod.val_natCast_of_lt (hr.trans_le h)]
      exact hr
  rw [hh,Finset.card_image_of_injOn,Finset.card_range]
  intro m hm n hn e
  have hh' := congrArg ZMod.val (add_left_cancel e)
  rwa [ZMod.val_natCast_of_lt ((Finset.mem_range.mp hm).trans_le h),
    ZMod.val_natCast_of_lt ((Finset.mem_range.mp hn).trans_le h)] at hh'

theorem diff_val (a b t : ZMod L) (h : (t-b).val ≤ (t-a).val) :
    (b-a).val = (t-a).val - (t-b).val := by
  have he : b-a = (((t-a).val - (t-b).val : ℕ) : ZMod L) := by
    rw [Nat.cast_sub h,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val];abel
  conv_lhs => rw [he]
  exact ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _))

theorem overlap (h : M ≤ L) {a b : ZMod L} (hf : ¬near M a b) :
    (arc M a ∩ arc M b).card = 2*M-L := by
  have he : arc M a ∪ arc M b = Finset.univ := by
    ext t
    simp only [arc,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    by_contra! ht
    apply hf
    rcases le_total (t-b).val (t-a).val with ha|hb
    · right; rw [diff_val _ _ _ ha]
      have := ZMod.val_lt (t-a)
      omega
    · left; rw [diff_val _ _ _ hb]
      have := ZMod.val_lt (t-b)
      omega
  have hh := Finset.card_union_add_card_inter (arc M a) (arc M b)
  rw [he,Finset.card_univ,ZMod.card,arc_size h,arc_size h] at hh
  omega

def choice (M : ℕ) (x : X L) : ZMod L :=
  if h : ∃ a, covers M a x then h.choose else 0
def r (M : ℕ) (i : Fin L) (x : X L) : ℝ := (x i - choice M x).val
def correct (M : ℕ) (i : Fin L) (x : X L) :=
  (∑ j, r M j x) / L - r M i x

theorem choice_ok {x : X L} (h : ∃ a, covers M a x) : covers M (choice M x) x := by
  rw [choice,dite_eq_left h]
  exact h.choose_spec

theorem match_edge {a b : ZMod L} {x : X L} {j : Fin L}
    (ha : covers M a x) (hb : covers M b (hop j x)) (hn : near M a b) :
    ∃ c : ℝ, ∀ i, (((hop j x i-b).val):ℝ) = ((x i-a).val:ℝ) + (if i=j then 1 else 0) + c := by
  let d (i : Fin L) : ℕ := if i=j then 1 else 0
  have hd (i : Fin L) : d i ≤ 1 := by unfold d; split <;> omega
  have he (i : Fin L) : hop j x i = x i + (d i:ZMod L) := by simp [hop_apply,d]
  rcases hn with h|h
  · refine ⟨((a-b).val:ℝ),fun i => ?_⟩
    have hh : hop j x i - b = (((x i-a).val+d i+(a-b).val:ℕ):ZMod L) := by
      rw [he,Nat.cast_add,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val];abel
    rw [hh,ZMod.val_natCast_of_lt (by have := ha i;have := hd i;omega)]
    simp [d]
  · refine ⟨-((b-a).val:ℝ),fun i => ?_⟩
    have hh : ((((hop j x i-b).val+(b-a).val:ℕ)):ZMod L) = (((x i-a).val+d i:ℕ):ZMod L) := by
      rw [Nat.cast_add,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val,he];abel
    have ht := congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt (by have := hb i;omega),
      ZMod.val_natCast_of_lt (by have := ha i;have := hd i;omega)] at ht
    have hu := congrArg (fun n : ℕ => (n:ℝ)) ht
    simpa [d,eq_sub_iff_add_eq,← sub_eq_add_neg] using hu

theorem good_step {x : X L} {j : Fin L} (i : Fin L)
    (ha : covers M (choice M x) x) (hb : covers M (choice M (hop j x)) (hop j x))
    (hn : near M (choice M x) (choice M (hop j x))) :
    disp i (j,x) + correct M i (hop j x) - correct M i x = 1 / (L:ℝ) := by
  obtain ⟨c,hc⟩ := match_edge ha hb hn
  have he (a : Fin L) : r M a (hop j x) = r M a x + (if a=j then 1 else 0) + c := hc a
  have hl := ppos L
  simp only [disp,correct,he,Finset.sum_add_distrib,Fintype.sum_ite_eq',Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem rough_correct (M : ℕ) (i : Fin L) (x : X L) : |correct M i x| ≤ L := by
  have h (j : Fin L) : 0 ≤ r M j x ∧ r M j x ≤ L :=
    ⟨Nat.cast_nonneg _,by unfold r;exact_mod_cast (ZMod.val_lt _).le⟩
  have h1 : 0 ≤ ∑ j, r M j x := Finset.sum_nonneg fun j _ => (h j).1
  have h2 : (∑ j, r M j x) ≤ ∑ _j : Fin L, (L:ℝ) := Finset.sum_le_sum fun j _ => (h j).2
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h2
  unfold correct
  rw [abs_le]
  constructor <;> linarith [(h i).1,(h i).2,div_nonneg h1 (ppos L).le,
    (div_le_iff₀ (ppos L)).mpr h2]

theorem rough (M : ℕ) (i j : Fin L) (x : X L) :
    (disp i (j,x) + correct M i (hop j x) - correct M i x)^2 ≤ (2*(L:ℝ)+1)^2 := by
  apply sq_le_sq'
  all_goals
    have h1 := abs_le.mp (rough_correct M i (hop j x))
    have h2 := abs_le.mp (rough_correct M i x)
    unfold disp; split <;> linarith

end LSM.Pure
