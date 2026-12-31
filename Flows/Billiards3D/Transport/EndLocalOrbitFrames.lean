import Flows.Billiards3D.Transport.TransportSpatial
import Flows.Billiards3D.Transport.EndLocalOrbitReturn

/-! # Regularity of the spatial and angular derivatives -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.History
open Guard
local notation "J" => (E3 × E3) × ℝ
local notation "D" => E2 × ℝ

open ContinuousLinearMap Transport
local notation "Frame" => E2 →L[ℝ] E3
local notation "X" => E3 × E3
variable {f : D → J} {x : D}

/-- Variation of the derivative at fixed tilt. -/
theorem Smooth.partial_lip (h : Smooth f x) :
    LocalLip (fun p : D => fderiv ℝ (fun u => f (u,p.2)) p.1) x := by
  let A := inl ℝ E2 ℝ
  have hc : ContDiff ℝ 1 (fun L : D →L[ℝ] J => L.comp A) :=
    contDiff_id.clm_comp contDiff_const
  refine ((of_c1 hc.contDiffAt).comp h.2).congr ?_
  filter_upwards [h.1.eventually (by simp)] with p hp
  have hA : HasFDerivAt (fun u : E2 => (u,p.2)) A p.1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  exact (((hp.differentiableAt one_ne_zero).hasFDerivAt.comp p.1 hA).fderiv).symm

section
variable {U E F G : Type} [NormedAddCommGroup U] {b : U} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Regular postcomposition. -/
theorem LocalLip.post {f : U → E} (hf : LocalLip f b) {g : E → F} (hg : ContDiff ℝ 1 g) :
    LocalLip (fun y => g (f y)) b := (of_c1 hg.contDiffAt).comp hf

/-- Local composition of linear operators. -/
theorem LocalLip.clm {u : U → F →L[ℝ] G} {v : U → E →L[ℝ] F}
    (hu : LocalLip u b) (hv : LocalLip v b) : LocalLip (fun y => (u y).comp (v y)) b := by
  have hc : ContDiff ℝ 1 (fun y : (F →L[ℝ] G) × (E →L[ℝ] F) => y.1.comp y.2) :=
    contDiff_fst.clm_comp contDiff_snd
  exact (hu.pair hv).post hc

/-- Local rank-one operators. -/
theorem LocalLip.rank {u : U → E →L[ℝ] ℝ} {v : U → F}
    (hu : LocalLip u b) (hv : LocalLip v b) : LocalLip (fun y => (u y).smulRight (v y)) b := by
  have hc : ContDiff ℝ 1 (fun y : (E →L[ℝ] ℝ) × F => y.1.smulRight y.2) :=
    contDiff_fst.smulRight contDiff_snd
  exact (hu.pair hv).post hc

/-- Local difference. -/
theorem LocalLip.sub {u v : U → E} (hu : LocalLip u b) (hv : LocalLip v b) :
    LocalLip (fun y => u y - v y) b := by
  have hc : ContDiff ℝ 1 (fun y : E × E => y.1 - y.2) := contDiff_fst.sub contDiff_snd
  exact (hu.pair hv).post hc

end

/-- Variation of the spatial and angular derivatives.
Subtracting the motion from the clock derivative preserves local Lipschitz bounds. -/
theorem Smooth.basic_frames (h : Smooth f x) :
    LocalLip (fun p : D => spatial (fun u => f (u,p.2)) p.1) x ∧
    LocalLip (fun p : D => spin (fun u => f (u,p.2)) p.1) x := by
  simp only [spatial,spin]
  refine ⟨LocalLip.sub ?_ ?_,?_⟩
  · exact (of_c1 contDiffAt_const).clm ((of_c1 contDiffAt_const).clm h.partial_lip)
  · exact ((of_c1 contDiffAt_const).clm h.partial_lip).rank (of_c1 h.1.fst.snd)
  · exact (of_c1 contDiffAt_const).clm ((of_c1 contDiffAt_const).clm h.partial_lip)

/-- Local bounds for the frame, its inverse and curvature. -/
theorem Smooth.frames (h : Smooth f x)
    (hi : Function.Injective (spatial (fun u => f (u,x.2)) x.1)) :
    LocalLip (fun p : D => spatial (fun u => f (u,p.2)) p.1) x ∧
    LocalLip (fun p : D => spin (fun u => f (u,p.2)) p.1) x ∧
    LocalLip (fun p : D => recover (spatial (fun u => f (u,p.2)) p.1)) x ∧
    LocalLip (fun p : D => bend (fun u => f (u,p.2)) p.1) x := by
  obtain ⟨hs,hv⟩ := h.basic_frames
  have hr := LocalLip.comp (f := fun p : D => spatial (fun u => f (u,p.2)) p.1)
    (x := x) (of_c1 (recover_smooth hi)) hs
  exact ⟨hs,hv,hr,hv.clm hr⟩

end Flows.Billiards3D.Front.Rotation.History
