module

public import Perm.BathHops

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Bath

open Function ZMod AddChar
variable {I F : Type} [Fintype I] [DecidableEq I] {L : ℕ} [NeZero L]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {W : Coupling L F} {t : ℝ}
theorem positive (hW : ∀ n y z, ⟪W n y,z⟫_ℂ = ⟪y,W n z⟫_ℂ)
    (hp : ∀ z : Ket I L F, 0 ≤ en (ham W t) z) :
    Positive (labels I L F) (ham W t) :=
  ⟨hp,ham_self W t hW,ham_sym W t⟩

theorem lattice (hn : 1 < Fintype.card I)
    (hW : ∀ n y z, ⟪W n y,z⟫_ℂ = ⟪y,W n z⟫_ℂ)
    (hp : ∀ z : Ket I L F, 0 ≤ en (ham W t) z) (Ω : Ket I L F)
    (h0 : ham W t Ω = 0) (hΩ : ‖Ω‖ = 1) (hs : ∀ (s : Sym I) x, Ω (x ∘ s) = Ω x)
    (i : I) (hq : sf (fun j => phase j Ω) < Fintype.card I) :
    ‖Q (labels I L F) i (phase i Ω)‖^2 =
        1 - sf (fun j => phase j Ω) / Fintype.card I ∧
    gap (ham W t) (st (labels I L F) i) =
        gap (ham W t) (fun y => y ∈ standard (labels I L F)) ∧
    gap (ham W t) (ns (labels I L F)) ≤ gap (ham W t) (st (labels I L F) i) ∧
    gap (ham W t) (st (labels I L F) i) ≤
      ((Fintype.card I:ℝ)-1) / (Fintype.card I - sf (fun j => phase j Ω)) *
      (1 - Real.cos (k L)) * kappa (hop t 1) (hop t (-1)) Ω := by
  have h : Ground (labels I L F) (ham W t) Ω :=
    ⟨hΩ,h0,hp,ham_self W t hW,fun g => PiLp.ext (hs g),ham_sym W t⟩
  have hc : cov (labels I L F) (fun j => phase j Ω) := fun g j => by rw [phase_sym,h.symm]
  have he := cov_norm hc i (by rw [LinearIsometryEquiv.norm_map,hΩ])
  refine ⟨he,full_standard h i hn ⟨_,Q_st _ i (phase i Ω),?_⟩,
    nearest_bound h (realized W t) phase_sym i hq⟩
  rw [he]
  let _ : Nonempty I := ⟨i⟩
  exact sub_pos.mpr ((div_lt_one (by positivity : (0:ℝ) < Fintype.card I)).mpr hq)

theorem lattice_limit {α : Type} {l : Filter α} [l.NeBot]
    (hW : ∀ n y z, ⟪W n y,z⟫_ℂ = ⟪y,W n z⟫_ℂ)
    (hp : ∀ z : Ket I L F, 0 ≤ en (ham W t) z) (i : I) (z : α → Ket I L F)
    (hz : ∀ n, ‖z n‖ = 1) (sym : ∀ n (g : Sym I) x, z n (x ∘ g) = z n x)
    (h0 : Tendsto (fun n => ‖ham W t (z n)‖) l (𝓝 0)) {S κ : ℝ}
    (hS : Tendsto (fun n => sf (fun j => phase j (z n))) l (𝓝 S))
    (hk : Tendsto (fun n => kappa (hop t 1) (hop t (-1)) (z n)) l (𝓝 κ))
    (hs : S < Fintype.card I) :
    gap (ham W t) (ns (labels I L F)) ≤ gap (ham W t) (st (labels I L F) i) ∧
    gap (ham W t) (st (labels I L F) i) ≤
      ((Fintype.card I:ℝ)-1) / (Fintype.card I - S) * (1 - Real.cos (k L)) * κ :=
  threshold_bound (positive hW hp) (realized W t) phase_sym i z hz
    (fun n g => PiLp.ext (sym n g)) h0 hS hk hs

end LSM.Bath
