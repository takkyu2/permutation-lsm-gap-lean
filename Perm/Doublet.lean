module

public import Perm.Dirichlet

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Doublet

theorem involutions : Function.Involutive flip₁ ∧ Function.Involutive flip₂ ∧
    Function.Involutive rev ∧ Function.Involutive swap := by
  unfold Function.Involutive
  decide

theorem real_model (s : ℝ) (z : Ket) (m : M) :
    J (J z) = z ∧ H s (J z) = J (H s z) ∧ H s (z ∘ swap) = H s z ∘ swap ∧
    J (probe m z) = probe (-m) (J z) ∧
    V (U m z) = U m (V z) ∧ V (W m z) = W m (V z) := by
  have hr : ∀ x, rev (flip₁ x) = flip₁ (rev x) ∧ rev (flip₂ x) = flip₂ (rev x) := by decide
  have hp : ∀ x, kinetic (rev x) = kinetic x := by simp [kinetic,rev]
  have hs : ∀ x, kinetic (swap x) = kinetic x := fun x => by unfold kinetic swap; exact add_comm _ _
  have hu : ∀ a b c : M, a + c - b = a - b + c := by decide
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · funext x
    simp [J,involutions.2.2.1 x]
  · funext x
    simp [H,J,V,hp,(hr x).1,(hr x).2]
  · funext x
    simp only [Function.comp_apply,H,hs,V]
    rw [show swap (flip₁ x) = flip₂ (swap x) from rfl,show swap (flip₂ x) = flip₁ (swap x)
      from rfl,add_comm (z _)]
  · funext x
    simp [probe,J,U,W,rev,sub_eq_add_neg,add_comm]
  · funext x
    simp [U,V,flip₁,flip₂,hu]
  · funext x
    simp [W,V,flip₁,flip₂,hu]

theorem kinetic_energy (s : ℝ) (z : Ket) :
    energy s z = ∑ i, ((kinetic i + s) * ‖z i‖^2 -
      ((conj (z i) * z (flip₁ i)).re + (conj (z i) * z (flip₂ i)).re)) := by
  unfold energy
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [H,V,mul_add,mul_neg,mul_add,mul_left_comm,conj_sq,
    Complex.add_re,Complex.re_ofReal_mul,Complex.ofReal_re,Complex.neg_re,Complex.add_re,sub_eq_add_neg]

theorem link_bound {ι : Type} [Fintype ι] (f : ι → ι) (hf : Function.Involutive f)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (z : ι → ℂ) :
    ∑ i, (conj (z i) * z (f i)).re ≤ ∑ i, w (f i) / w i * ‖z i‖^2 := by
  let g := fun i => w (f i) / w i * ‖z i‖^2
  let c := fun i => (conj (z i) * z (f i)).re
  have hh (i : ι) : 2 * c i ≤ g i + g (f i) := by
    have hsq := sq_nonneg ‖(w (f i) : ℂ) * z i - (w i:ℂ) * z (f i)‖
    simp only [norm_sub_sq (𝕜 := ℝ),Complex.inner,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs,RCLike.re_to_real,map_mul,Complex.conj_ofReal] at hsq
    rw [show (w i:ℂ) * z (f i) * ((w (f i):ℂ) * conj (z i)) =
      (↑(w i * w (f i) : ℝ) : ℂ) * (conj (z i) * z (f i)) by push_cast;ring,
      Complex.re_ofReal_mul] at hsq
    simp only [g,c,hf i]
    have hi := hw i
    have hj := hw (f i)
    field_simp
    linarith only [hsq]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, show (∑ i, g (f i)) = ∑ i, g i from Equiv.sum_comp (hf.toPerm) g] at ht
  change ∑ i, c i ≤ ∑ i, g i
  linarith

def a (s : ℝ) := 2*((s+6)^2-2)
def b (s : ℝ) := s*((s+6)^2-2)
def c (s : ℝ) := s*(s+6)
def d (s : ℝ) := 2*s

theorem root : ∃ s ∈ Set.Icc (1/2:ℝ) 1, P s = 0 := by
  have hh : Continuous P := by unfold P; fun_prop
  exact intermediate_value_Icc (a := 1/2) (b := 1) (by norm_num) hh.continuousOn
    (show (0:ℝ) ∈ Set.Icc (P (1/2)) (P 1) by norm_num [P])

def coeff (s : ℝ) (x : State) : ℝ :=
  if x.2.2 then
    if x.1 + x.2.1 = 0 then (if x.1 = 0 then a s else c s) else 0
  else
    if x.1 + x.2.1 = 1 then (if x.1 = 2 then d s else b s) else 0

def support (x : State) : Bool :=
  if x.2.2 then decide (x.1 + x.2.1 = 0) else decide (x.1 + x.2.1 = 1)
def spare (x : State) : ℝ := if support x ∨ support (rev x) then 0 else 1
def super (s : ℝ) (x : State) := coeff s x + coeff s (rev x) + spare x
def vec (s r : ℝ) (x : State) := (↑(r * coeff s x) : ℂ)

set_option maxHeartbeats 1000000 in
theorem eq_coeff (s : ℝ) (hs : P s = 0) (x : State) :
    (kinetic x + s) * coeff s x = coeff s (flip₁ x) + coeff s (flip₂ x) := by
  have ha : s * a s = b s + b s := by unfold a b; ring
  have hb : (3+s) * b s = a s + c s := by unfold a b c; unfold P at hs; linarith
  have hc : (6+s) * c s = b s + d s := by unfold b c d; ring
  have hd : (6+s) * d s = c s + c s := by unfold c d; ring
  rcases x with ⟨m,n,r⟩
  fin_cases m <;> fin_cases n <;> cases r <;>
    norm_num [kinetic,coeff,flip₁,flip₂,step,Fin.reduceAdd] <;>
    first | exact ha | exact hb | exact hc | exact hd | linarith only [ha,hb,hc,hd]

theorem eigen (s r : ℝ) (hs : P s = 0) : H s (vec s r) = 0 := by
  funext x
  simp only [H,vec,V,Pi.zero_apply,← Complex.ofReal_mul,← Complex.ofReal_add,
    ← Complex.ofReal_neg,Complex.ofReal_eq_zero]
  linear_combination r * eq_coeff s hs x

theorem super_pos (s : ℝ) (hs : 1/2 ≤ s) (x : State) : 0 < super s x := by
  have hl : 0 < s := by linarith
  have he : 0 < (s+6)^2-2 := by nlinarith
  have hh (y : State) : (if support y then 0 < coeff s y else coeff s y = 0) := by
    unfold coeff support a b c d
    cases y.2.2 <;> simp <;> split_ifs <;> first | positivity | simp_all
  have h1 := hh x
  have h2 := hh (rev x)
  unfold super spare
  cases e1 : support x <;> cases e2 : support (rev x) <;>
    simp [e1,e2] at h1 h2 ⊢ <;> linarith

theorem super_sub (s : ℝ) (hs : P s = 0) (hn : 1/2 ≤ s) (x : State) :
    super s (flip₁ x) + super s (flip₂ x) ≤ (kinetic x + s) * super s x := by
  have hr : ∀ y, rev (flip₁ y) = flip₁ (rev y) ∧ rev (flip₂ y) = flip₂ (rev y) := by decide
  have hp : kinetic (rev x) = kinetic x := by simp [kinetic,rev]
  have hsp : spare (flip₁ x) + spare (flip₂ x) ≤ (kinetic x + s) * spare x := by
    rcases x with ⟨m,n,r⟩
    fin_cases m <;> fin_cases n <;> cases r <;>
      norm_num [spare,support,flip₁,flip₂,step,rev,kinetic,Fin.reduceAdd,show -(1:M) = 2 by decide,show -(2:M) = 1 by decide] <;> linarith
  have hh := eq_coeff s hs (rev x)
  rw [hp] at hh
  unfold super
  rw [(hr x).1,(hr x).2]
  linarith only [hsp,hh,eq_coeff s hs x]

theorem positive (s : ℝ) (hs : P s = 0) (hn : 1/2 ≤ s) (z : Ket) : 0 ≤ energy s z := by
  rw [kinetic_energy,Finset.sum_sub_distrib,Finset.sum_add_distrib,sub_nonneg]
  have hp := super_pos s hn
  refine (add_le_add (link_bound flip₁ involutions.1 _ hp z)
    (link_bound flip₂ involutions.2.1 _ hp z)).trans ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [← add_mul,← add_div]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hp x)).mpr (super_sub s hs hn x)) (sq_nonneg _)

theorem emass (s r : ℝ) :
    mass (vec s r) = r^2 * (a s ^2 + 2 * b s ^2 + 2 * c s ^2 + d s ^2) := by
  norm_num [mass,vec,coeff,Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool,
    Complex.norm_real,Real.norm_eq_abs,Fin.reduceAdd]
  ring

set_option maxHeartbeats 1500000 in
theorem split_energy (s r : ℝ) :
    energy s (probe 1 (vec s r)) - energy s (probe 2 (vec s r)) =
      -6 * (r * (b s - d s))^2 := by
  norm_num [energy,probe,U,W,H,V,vec,kinetic,coeff,flip₁,flip₂,step,
    Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool,Fin.reduceAdd,Fin.reduceSub,show -(1:M) = 2 by decide,show -(2:M) = 1 by decide,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  simp +decide
  ring

theorem disjoint (s r : ℝ) :
    vec s r ∘ swap = vec s r ∧ ∀ x, conj (vec s r x) * J (vec s r) x = 0 := by
  constructor
  · funext ⟨m,n,b⟩
    fin_cases m <;> fin_cases n <;> cases b <;> norm_num [swap,vec,coeff,Fin.reduceAdd]
  · rintro ⟨m,n,b⟩
    fin_cases m <;> fin_cases n <;> cases b <;>
      norm_num [J,rev,vec,coeff,Fin.reduceAdd,show -(1:M) = 2 by decide,show -(2:M) = 1 by decide]

theorem doublet :
    ∃ (s : ℝ) (z : Ket), 1/2 ≤ s ∧ s ≤ 1 ∧ P s = 0 ∧
      mass z = 1 ∧ mass (J z) = 1 ∧ z ∘ swap = z ∧ J z ∘ swap = J z ∧
      (∑ x, conj (z x) * J z x) = 0 ∧ H s z = 0 ∧ H s (J z) = 0 ∧
      (∀ y, 0 ≤ energy s y) ∧ energy s (probe 1 z) < energy s (probe 2 z) := by
  obtain ⟨s,⟨hs,hs'⟩,he⟩ := root
  let N := a s ^2 + 2 * b s ^2 + 2 * c s ^2 + d s ^2
  have hl : 0 < s := by linarith
  have hn : 0 < N := by unfold N d; positivity
  let r := (Real.sqrt N)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hm : mass (vec s r) = 1 := by
    rw [emass]
    change (Real.sqrt N)⁻¹^2 * N = 1
    rw [inv_pow,Real.sq_sqrt hn.le,inv_mul_cancel₀ hn.ne']
  have hz := eigen s r he
  have hw := disjoint s r
  refine ⟨s,vec s r,hs,hs',he,hm,?_,hw.1,?_,?_,hz,?_,positive s he hs,?_⟩
  · change ∑ x, ‖conj (vec s r (rev x))‖^2 = 1
    simp only [Complex.norm_conj]
    exact (Equiv.sum_comp involutions.2.2.1.toPerm (fun x => ‖vec s r x‖^2)).trans hm
  · funext x
    have hsr : rev (swap x) = swap (rev x) := rfl
    rw [Function.comp_apply,J,J,hsr,show vec s r (swap (rev x)) = vec s r (rev x) from
      congrFun hw.1 _]
  · exact Finset.sum_eq_zero fun x _ => hw.2 x
  · rw [(real_model s _ 1).2.1,hz]
    funext x; simp [J]
  · have hb : 0 < b s - d s := by
      have h : 0 < (s+6)^2-4 := by nlinarith
      unfold b d
      linarith only [mul_pos hl h]
    apply sub_neg.mp
    rw [split_energy]
    exact mul_neg_of_neg_of_pos (by norm_num) (pow_pos (mul_pos hr hb) _)

theorem hermitian (s : ℝ) (x y : Ket) :
    ∑ i, conj (x i) * H s y i = ∑ i, conj (H s x i) * y i := by
  have reindex (u : State → State) (hu : Function.Involutive u) :
      (∑ i, conj (x i) * y (u i)) = ∑ i, conj (x (u i)) * y i :=
    Fintype.sum_equiv hu.toPerm _ _ fun i => by
      change conj (x i) * y (u i) = conj (x (u (u i))) * y (u i)
      rw [hu i]
  simp only [H,V,map_add,map_mul,map_neg,Complex.conj_ofReal,mul_add,mul_neg,add_mul,
    neg_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  rw [reindex flip₁ involutions.1,reindex flip₂ involutions.2.1]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

end LSM.Doublet
