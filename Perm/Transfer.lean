module

public import Perm.Operator
public import Perm.Standard

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Raw

variable {V A : Type} [Fintype V] [Fintype A] [Nonempty V]

variable {I : Type} [Fintype I] [DecidableEq I] {H : Hopping V A} {R : Relabel I V}

omit [Fintype I] [DecidableEq I] in
theorem packed_gap {K : Module.End ℂ (Hilb V)} {ω : Hilb V}
    (hk : Ground (labels R) K ω)
    (he : ∀ z : V → ℂ, en K (pack z) = energy H 0 0 z - E₀ H * sqMass z)
    {P : (V → ℂ) → Prop} {P' : Hilb V → Prop}
    (h : ∀ z, P' (pack z) ↔ P z) (hne : ∃ z, P z ∧ z ≠ 0) :
    energyGap H P = gap K P' := by
  obtain ⟨z,hz,hz'⟩ := hne
  have hw := positive_mass hz'
  apply le_antisymm
  · refine lower ⟨_,(h z).mpr hz,by rw [pack_norm];exact hw⟩ ?_
    intro v hv hv'
    let w := v.ofLp
    have hp := (h w).mp hv
    have hn : 0 < sqMass w := by rw [← pack_norm]; exact hv'
    have ht := (le_div_iff₀ hn).mp (bottom_trial H 0 0 hp hn)
    change energyGap H P * ‖pack w‖^2 ≤ en K (pack w)
    rw [energyGap,he,pack_norm,sub_mul]
    linarith only [ht]
  · rw [energyGap,le_sub_iff_add_le]
    refine lower ⟨_,hz,hw⟩ ?_
    intro w hp hn
    have hm : 0 < ‖pack w‖^2 := by rw [pack_norm]; exact hn
    have ht := (le_div_iff₀ hm).mp (trial (W := fun x : Hilb V => ‖x‖^2) (P := P') hk.pos ((h w).mpr hp) hm)
    rw [he,pack_norm] at ht
    rw [add_mul]
    exact le_sub_iff_add_le.mp ht

theorem full_bottom (h : ∀ s, moves H 0 0 (R s)) (hn : 1 < Fintype.card I)
    (i : I) (hne : ∃ z, Gtag R i z ∧ z ≠ 0) :
    energyGap H (Gtag R i) = energyGap H (full R) := by
  obtain ⟨K,ω,hk,he⟩ := operator h
  rw [packed_gap hk he (pack_tag R i) hne]
  obtain ⟨z,hz,h0⟩ := hne
  have ht := (pack_tag R i z).mpr hz
  rw [full_standard hk i hn ⟨pack z,ht,by rw [pack_norm];exact positive_mass h0⟩]
  exact (packed_gap hk he (P' := fun x => x ∈ standard (labels R)) (fun _ => Iff.rfl)
    ⟨z,st_subset ht,h0⟩).symm

omit [Nonempty V] in
theorem dressed_projection (p : V → ℝ) (x : I → V → ℂ) (hx : ensemble R x)
    (hp : ∀ s i, p (R s i) = p i) (i : I) :
    Q (labels R) i (pack (lift p (x i))) = pack (lift p (active x i)) := by
  let M : (V → ℂ) →ₗ[ℂ] Hilb V :=
    { toFun := fun z => pack (lift p z)
      map_add' := fun u v => PiLp.ext fun j => mul_add _ (u j) (v j)
      map_smul' := fun a z => PiLp.ext fun j => mul_left_comm _ a (z j) }
  have hc : cov (labels R) (fun j => M (x j)) := by
    intro s j
    apply PiLp.ext
    intro v
    have ht := congrFun (hx s j) (R s⁻¹ v)
    rw [Function.comp_apply,← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one,
      Equiv.Perm.one_apply] at ht
    change (p (R s⁻¹ v):ℂ) * x j (R s⁻¹ v) = (p v:ℂ) * x (s j) v
    rw [hp,ht]
  change Q _ _ (M (x i)) = M (active x i)
  rw [cov_Q hc,active,map_sub]
  simp only [mean,map_smul,map_sum]

end LSM.Raw
