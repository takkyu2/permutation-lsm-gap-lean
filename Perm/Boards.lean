module

public import Perm.Collisions

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function

abbrev Board := Site × G
abbrev Row := Board → ℂ
def base : X := fun i => (i.val:Site)
def code (b : Board) := frame b.1 b.2 base
def read (z : Vec) : Row := z ∘ code
def write (u : Row) (x : X) := ∑ b, if code b = x then u b else 0

theorem code_apply (h : Site) (p : G) (i : I) :
    code (h,p) i = h + base (p i) := rfl

theorem base_inj : Injective base := by
  intro i j
  exact (show ∀ i j, base i = base j → i = j by decide) _ _

theorem code_clear (b : Board) : clear (code b) := by
  rw [clear_iff]
  exact fun _ _ h => b.2.injective (base_inj (add_left_cancel h))

theorem sum_code (b : Board) :
    ∑ i, code b i = 4*b.1 + ∑ i, base i := by
  rcases b with ⟨h,p⟩
  simp only [code_apply,Finset.sum_add_distrib,Equiv.sum_comp,Finset.sum_const,
    Finset.card_univ,I,Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem code_inj : Injective code := by
  intro b c h
  have he := sum_code b
  rw [h,sum_code] at he
  have hh := (show ∀ a b : Site, 4*a = 4*b → a = b by decide) c.1 b.1 (add_right_cancel he)
  refine Prod.ext hh.symm (Equiv.ext fun i => base_inj ?_)
  have ht := congrFun h i
  simp only [code,frame_val,hh] at ht
  exact add_left_cancel ht

theorem rep {x : X} (hx : clear x) : ∃ b, code b = x := by
  let f : Board → (I ↪ Site) := fun b => ⟨code b,(clear_iff _).mp (code_clear b)⟩
  have he : Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨fun _ _ h => code_inj (congrArg DFunLike.coe h),?_⟩
    simp only [Board,Site,G,Sym,Fintype.card_prod,Fintype.card_perm,Fintype.card_embedding_eq,
      I,Fintype.card_fin,ZMod.card]
    decide
  obtain ⟨b,hb⟩ := he.2 ⟨x,(clear_iff x).mp hx⟩
  exact ⟨b,congrArg DFunLike.coe hb⟩

@[simp] theorem write_code (u : Row) (b : Board) : write u (code b) = u b := by
  simp [write,code_inj.eq_iff]

@[simp] theorem read_write (u : Row) : read (write u) = u := funext fun b => write_code u b

theorem write_off (u : Row) {x : X} (hx : ¬clear x) : write u x = 0 := by
  unfold write
  exact Finset.sum_eq_zero fun b _ => ite_eq_right (fun h : code b = x => hx (h ▸ code_clear b))

theorem split_vec (z : Vec) : z = write (read z) + R z := by
  funext x
  by_cases h : clear x
  · obtain ⟨b,rfl⟩ := rep h
    rw [Pi.add_apply,write_code,R,ite_eq_left h,add_zero]; rfl
  · rw [Pi.add_apply,write_off _ h,R,ite_eq_right h,zero_add]

theorem dot_write (u : Row) (v : Vec) : dot (write u) v = dot u (read v) := by
  simp only [dot,write,map_sum,Finset.sum_mul,Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single (code b)]
  · rw [ite_eq_left rfl]; rfl
  · intro x _ h; simp [Ne.symm h]
  · simp

theorem write_norm (u : Row) : sqMass (write u) = sqMass u := by
  rw [← dot_self,dot_write,read_write,dot_self]

theorem read_R (z : Vec) : read (R z) = 0 := by
  funext b
  rw [read,comp_apply,R,ite_eq_left (code_clear b)]; rfl

theorem cross_R (u : Row) (v : Vec) : dot (write u) (R v) = 0 := by
  rw [dot_write,read_R]
  simp [dot]

theorem split_mass (z : Vec) : sqMass z = sqMass (read z) + sqMass (R z) := by
  conv_lhs => rw [split_vec z,norm_plus,write_norm,cross_R]
  ring

theorem write_add (u v : Row) : write (u+v) = write u + write v := by
  funext x
  by_cases h : clear x
  · obtain ⟨b,rfl⟩ := rep h
    simp
  · simp only [Pi.add_apply,write_off _ h,zero_add]

theorem code_right (b : Board) (s : G) :
    code b ∘ s = code (b.1,b.2*s) := rfl

theorem code_left (h : Site) (p : G) (x : X) :
    frame h p x = fun i => h + x (p i) := rfl

theorem frame_code (h : Site) (p : G) (b : Board) :
    frame h p (code b) = code (h + b.1,b.2*p) := by
  funext i
  simp only [code,frame_val,Equiv.Perm.mul_apply,add_assoc]

end LSM.BH
