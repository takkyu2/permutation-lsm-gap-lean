module

public import Perm.Correlation

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

variable {I : Type} [Fintype I] [DecidableEq I]
variable {S : Finset I} {z u : Wave I}

theorem orthogonal (h0 : z ≠ 0) (hz : harmonic S z) (hf : fixedBy S z) (hu : fixedBy S u)
    (h : corr u z = 0) {x : Wave I} (hx : x ∈ orbitSpan z) : corr u x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    have he := correlation hz hf hu hz hf hf g
    rw [h,zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (corr_zero h0)
  | zero => exact map_zero _
  | add x y _ _ h k => rw [map_add,h,k,add_zero]
  | smul c x _ h => rw [map_smul,h,smul_zero]

theorem fixed_line (h0 : z ≠ 0) (hz : harmonic S z) (hf : fixedBy S z)
    (hu : fixedBy S u) (hx : u ∈ orbitSpan z) : ∃ a : ℂ, u = a • z := by
  let a := corr z u / corr z z
  let w := u - a • z
  have hw : fixedBy S w := by
    intro g hg
    change move g (u - a • z) = _
    rw [map_sub,map_smul,show move g z = z from hf g hg,show move g u = u from hu g hg]
  have hh : corr z w = 0 := by
    unfold w a
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ (corr_zero h0),sub_self]
  have hh' : corr w z = 0 := by
    have he := congrArg (fun c => conj c) hh
    simpa [corr,map_sum,mul_comm] using he
  have hn := orthogonal h0 hz hf hw hh'
    ((orbitSpan z).sub_mem hx ((orbitSpan z).smul_mem a (orbit_self z)))
  exact ⟨a,sub_eq_zero.mp (by_contra fun h => corr_zero h hn)⟩

theorem irreducible (h0 : z ≠ 0) (hz : harmonic S z) (hf : fixedBy S z) :
    simpleOrbit z := by
  refine ⟨h0,orbit_stable z,?_⟩
  rintro W hW hw ⟨x,hx,hx'⟩
  obtain ⟨T,n,hn,hm,hi,he⟩ := retract hw
  have ht : T z ≠ 0 := by
    intro h
    have hs : orbitSpan z ≤ LinearMap.ker T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      change T (right g z) = 0
      rw [he,h]; rfl
    have hh : T x = 0 := hs (hW hx)
    rw [hi x hx] at hh
    exact smul_ne_zero hn hx' hh
  have hu : fixedBy S (T z) := by
    intro g hg
    rw [← he,hf g hg]
  obtain ⟨a,ha⟩ := fixed_line h0 hz hf hu (hW (hm z))
  have ha' : a ≠ 0 := by intro h;rw [h,zero_smul] at ha; exact ht ha
  have hy := W.smul_mem a⁻¹ (hm z)
  rw [ha,inv_smul_smul₀ ha'] at hy
  exact le_antisymm hW (orbit_min hw hy)

end LSM.Ring
