import Flows.Billiards3D.Transport.TransportReady

/-! # Identification of the intrinsic frame at the initial plane -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open History Guard Angular
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3

namespace Disk
variable {D : Disk} {k : ℕ} {p : Label}

variable {U : Bounds} {L h M : ℝ}

/-- The frame at the plane. -/
theorem at_plane (hg : Regular (ball D.z D.δ) D.τ D.g L)
    (hu : p.1 ∈ ball D.z D.δ) (ha : ‖p.2 • D.a‖ ≤ 1/4) :
    let s := slope D.g (p.2 • D.a) p.1
    Function.Injective (D.A 0 p) ∧ recover (D.A 0 p) = Transverse.along D.F s ∧
    D.K 0 p = Transverse.curvature D.F D.g (p.2 • D.a) p.1 ∧
    ∀ v, D.A 0 p (recover (D.A 0 p) v) = perpOp (D.pos 0 p).2 v := by
  intro s
  have hs := inside (hg.small _ hu) ha
  have hf : D.sectionMap 0 p.2 =ᶠ[𝓝 p.1] (fun v =>
      ((D.F.Q v,velocity D.F D.g (p.2 • D.a) v),time D.τ D.z (p.2 • D.a) v)) := by
    filter_upwards with v
    simp [sectionMap,History.raw,state,arrivalAt_zero]
  obtain ⟨hA,hB⟩ := initial_frame hf ((hg.smooth _ hu).1.differentiableAt one_ne_zero)
    (hg.grad _ hu) hs
  obtain ⟨hi,hp,hr⟩ := plane_recovery D.F hs hA
  refine ⟨hi,hr,?_,fun v => ?_⟩
  · rw [K,bend,hB,hr]
    rfl
  let w := recover (D.A 0 p) v
  let n := lift D.F s
  let b := ⟪D.F.N,v⟫*(altitude s)⁻¹
  have he : v = D.F.E w + b • n := by
    unfold w A
    rw [hr]
    exact Transverse.split D.F hs v
  have hw := hp w
  rw [hA,velocity,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,(unit D.F hs).1] at hw
  have hv : ⟪n,v⟫ = ⟪w,s⟫+b := by
    rw [real_inner_comm,he,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      show ‖n‖ = 1 from (unit D.F hs).1]
    change ⟪D.F.E w,n⟫ - ⟪w,s⟫ * (1:ℝ)^2 = 0 at hw
    linarith
  change spatial (D.sectionMap 0 p.2) p.1 w = perpOp n v
  rw [hA,perpOp_apply,hv,he,add_smul]
  change D.F.E w - ⟪w,s⟫ • n = _
  abel

/-- Uniform bound at the plane. -/
theorem initial_cone {ℓ : StdPair} (hh : 0 ≤ h) (hc : Centered D.P ℓ D.F h)
    (hg : Regular (ball D.z D.δ) D.τ D.g L) (he : D.g = grad D.F ℓ)
    (hu : p.1 ∈ ball D.z D.δ) (hv : p.1 ∈ domain D.F ℓ) (ha : ‖p.2 • D.a‖ ≤ 1/4)
    (hm : ‖Transverse.curvature D.F D.g (p.2 • D.a) p.1‖ ≤ M) :
    D.jet 0 p ∈ coneSet (angularBounds D.P hh M) := by
  obtain ⟨_,hr,hk,hw⟩ := at_plane hg hu ha
  have hs := inside (hg.small _ hu) ha
  have hp : (D.pos 0 p).2 = velocity D.F D.g (p.2 • D.a) p.1 := by
    simp [pos,sectionMap,History.raw,state]
  have hz : recover (D.A 0 p) (D.pos 0 p).2 = 0 := by
    rw [hp,hr]; exact Transverse.along_ray D.F hs
  rw [jet,hk,hp,he]
  rw [he] at hm
  obtain ⟨hn,_,hsym,ho,hl⟩ := Transverse.common hc hv ha hh hm
  rw [hp,he] at hz
  rw [he] at hs
  refine cone_mem (unit D.F hs).1 hn hsym ho hl hz (fun v hv => ?_)
  have hy := hw v
  rw [hp,he,perpOp_apply,real_inner_comm,hv,zero_smul,sub_zero] at hy
  exact hy

/-- Rank at all depths. -/
theorem Ready.rank (h : D.Ready U) (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (hc : p ∈ closure (D.live k)) : Function.Injective (D.A k p) := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · exact (at_plane h.regular hu ((h.inside hl).le.trans (h.aperture.2.trans h.radius.2))).1
  exact h.charts.rank h.adm U.nonneg.2.1 hl hu hk (h.smooth hu hl hc)

end Disk
end Flows.Billiards3D.Front.Rotation.Transport
