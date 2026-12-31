import Flows.Billiards3D.Rectangles.SmallBijection

/-! # SmallChart -/

open Billiard3D Billiard3D.Table Real Set Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Window
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {x y : E3 × E3} {r K : ℝ}

namespace Data
variable (W : Data T)

/-- The local section coordinates have an open
target, with an inverse given by the explicit shifted graph. -/
theorem local_bijective (S : Projection T M) :
    BijOn (W.localCoord S) (W.source S ∩ surface S) W.target := by
  have h := W.bijective S
  constructor
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := h.surjOn hp
    rw [W.compute S hx]
    exact (W.back_mem hx).1
  constructor
  · intro p hp q hq he
    obtain ⟨x,hx,rfl⟩ := h.surjOn hp
    obtain ⟨y,hy,rfl⟩ := h.surjOn hq
    rw [W.compute S hx,W.compute S hy] at he
    have hh := congrArg W.forward he
    rw [(W.back_mem hx).2,(W.back_mem hy).2] at hh
    exact congrArg S.project hh
  intro p hp
  obtain ⟨hy,he⟩ := W.forward_mem hp
  exact ⟨_,h.mapsTo hy,(W.compute S hy).trans he⟩

/-- Back bound. -/
theorem back_bound (hx : x ∈ W.window) (hy : y ∈ W.window) :
    dist (W.back x) (W.back y) ≤ (1+offset T)*dist x y ∧
    dist x y ≤ 3*(1+offset T)*dist (W.back x) (W.back y) := by
  have ht := offset_pos W.horizon
  constructor
  · have h := flow_bound (-(offset T)) x y
    rw [abs_neg,abs_of_pos ht] at h
    exact (W.F.project_le _ _).trans h
  have h := flow_bound (offset T) (flow0 (-(offset T)) x) (flow0 (-(offset T)) y)
  rw [uncancel,uncancel,abs_of_pos ht] at h
  have hu := W.F.reverse (W.cover _ hx) (W.cover _ hy)
  refine h.trans ?_
  rw [mul_comm 3 (1+offset T),mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

/-- The section chart with a prescribed common
bound for the coordinates and their inverse. -/
def chart (S : Projection T M) (hK : 3*(1+offset T) ≤ K) : Chart S K where
  domain := W.source S
  target := W.target
  source_open := isOpen_ball
  target_open := W.open_target
  coord := W.localCoord S
  bijection := W.local_bijective S
  bound := by
    intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := (W.bijective S).surjOn hp
    obtain ⟨y,hy,rfl⟩ := (W.bijective S).surjOn hq
    rw [W.compute S hx,W.compute S hy,W.projected S hx hy]
    obtain ⟨hu,hv⟩ := W.back_bound hx hy
    exact ⟨hu.trans (mul_le_mul_of_nonneg_right (by linarith [offset_pos W.horizon])
      dist_nonneg),hv.trans (mul_le_mul_of_nonneg_right hK dist_nonneg)⟩

end Data

end Flows.Billiards3D.Section.Window
