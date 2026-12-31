import Flows.Billiards3D.Transport.TransportPullback
import Flows.Billiards3D.Transport.EndLocalLipChart
import Flows.Billiards3D.Transport.EndLocalReadout

/-! # Regularity of physical displacements before multiplication by the weights -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard Angular Smoothing
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {D : Disk} {k : ℕ} {p : Label} {s ε : ℝ} {H G : J → ℝ}
open History
variable {U : Bounds}

/-- Openness of the histories at intermediate tilts.
This argument is independent of the density of the initial labels. -/
theorem Ready.live_near (h : D.Ready U) (hl : p.2 ∈ Ioo (0:ℝ) 1) (hp : p ∈ D.live k) :
    D.live k ∈ 𝓝 p := by
  have hc : ∀ᶠ q in 𝓝 p, ∀ i : Fin k, D.cut i q ≠ 0 := by
    refine eventually_all.mpr fun i => ?_
    have hh : p ∈ D.live i := retained_mono i.isLt.le hp
    exact (h.cut_smooth hl hh).continuousAt.eventually_ne (hp.2.2 i i.isLt)
  filter_upwards [hc,continuousAt_fst.eventually (isOpen_ball.mem_nhds hp.1),
    continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hl)] with q hq hu hv
  exact ⟨hu,h.inside hv,fun i hi => hq ⟨i,hi⟩⟩

/-- Angular vector before weighting. -/
theorem Ready.angle_lip (h : D.Ready U) (hl : p.2 ∈ Ioo (0:ℝ) 1) (hp : p ∈ D.live k) :
    LocalLip (D.angle k) p := by
  induction k with
  | zero =>
    have hv : ContDiffAt ℝ 1 (fun x : Label => slope D.g (x.2 • D.a) x.1) p :=
      ((h.regular.smooth _ hp.1).1.comp p contDiffAt_fst).add
        (contDiffAt_snd.smul contDiffAt_const)
    have h₁ := smooth_altitude (Rotation.inside (h.regular.small _ hp.1)
      ((h.inside hl).le.trans (h.aperture.2.trans h.radius.2)))
    have ht : ContDiffAt ℝ 1 (fun x : Label => vertical D.F D.g D.a x.2 x.1) p :=
      contDiffAt_const.add ((((h₁.fderiv_right (m := 1) (by simp)).comp p hv).clm_apply
        contDiffAt_const).smul contDiffAt_const)
    exact of_c1 ht
  | succ n ih =>
    obtain ⟨R,_,hr,_,he⟩ := h.operators hp.1 hl (subset_closure hp)
    refine (lip_apply hr (ih (retained_mono (Nat.le_succ n) hp))).congr ?_
    filter_upwards [h.live_near hl hp,he] with q hq hq'
    simp only [Disk.angle,(hq' hq).1]

/-- Physical tangent vector.
Recover the tangent displacement from its coordinates using the frame. -/
theorem Ready.tangent_lip (h : D.Ready U) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (hx : p ∈ D.live (k+1)) : LocalLip (D.tangent k) p := by
  have hp : p ∈ D.live k := retained_mono (Nat.le_succ k) hx
  have hh := h.smooth hp.1 hl (subset_closure hp)
  have ha : LocalLip (D.A k) p := (Smooth.basic_frames hh).1
  obtain ⟨_,S,_,hs,he⟩ := h.operators hx.1 hl (subset_closure hx)
  refine (lip_apply ha (lip_apply hs (h.angle_lip hl hp))).congr ?_
  filter_upwards [h.live_near hl hx,he,continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hl)]
    with q hq hq' hl'
  rw [← (hq' hq).2]
  have hh' : q ∈ D.live k := retained_mono (Nat.le_succ k) hq
  exact ((h.regularAt k q hh'.1 hl' hh'.2.2).lift _ (h.tangent_perp hl' hh')).1

end Flows.Billiards3D.Front.Rotation.Transport.Disk
