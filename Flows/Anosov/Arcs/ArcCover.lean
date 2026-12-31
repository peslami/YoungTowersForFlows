module

public import Flows.Anosov.Arcs.ArcPrescribed

/-! # Measured arc boxes covering the manifold -/

@[expose] public section
open Flows.Framework
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Arcs
section Construction
open Flows.Anosov.Flow Visits Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {ρ : Chart M → ℝ}

/-- Choose a chart before its radius.
The origin remains at the prescribed point. -/
theorem chart_at (A : Flow M) (h : ∀ b, A.Adapted b → (0:Coordinates) ∈ b.target → 0 < ρ b) (p : M) :
    ∃ U : Passage.Box A, p ∈ U.b.source ∧ U.b p = 0 ∧ 2*U.r < ρ U.b := by
  obtain ⟨W,hp,hz⟩ := Passage.Box.around A p
  have h₀ := h W.b W.adapted (hz ▸ W.b.map_source hp.1)
  let r := min W.r (ρ W.b/4)
  have hr : 0 < r := lt_min W.pos (by positivity)
  have hw : r ≤ W.r := min_le_left _ _
  have hr' : 2*r < ρ W.b := by
    have hs : r ≤ ρ W.b/4 := min_le_right _ _
    linarith
  have hs : 2*r ≤ 2*W.r := by linarith
  let V : Heights.Window A := ⟨W.b,W.adapted,r,hr,(closedBall_subset_closedBall hs).trans W.outer,
    fun z hz => W.sides _ (closedBall_subset_closedBall hs hz)⟩
  exact ⟨⟨V,hw.trans W.size,fun u hu v hv =>
    W.short u (closedBall_subset_closedBall hs hu) v (closedBall_subset_closedBall hs hv)⟩,
    hp.1,hz,hr'⟩

/-- A compact subrectangle around the disk center. -/
def central (U : Passage.Box A) : PlaqueDomain U :=
  let E := closedBall (0:ℝ) (U.r/2)
  have hs : E ⊆ ball 0 U.r := closedBall_subset_ball (half_lt_self U.pos)
  have hz : (0:ℝ) ∈ E := mem_closedBall_self (half_pos U.pos).le
  let R : Heights A U.b := {
    U.toWindow.heights with
    I := E
    J := E
    first := (convex_closedBall _ _).ordConnected
    second := (convex_closedBall _ _).ordConnected
    target := fun z h => U.toWindow.heights.target z ⟨hs h.1,hs h.2⟩
    ha := hz
    hd := hz }
  ⟨R,hs,hs,isCompact_closedBall _ _,isCompact_closedBall _ _⟩

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
open Relative

/-- Availability of measured disks.
The radius is chosen in each adapted chart before the compact rectangle. -/
def Disks (A : Flow M) (μ : Measure M) :=
  ∃ ρ : Chart M → ℝ, (∀ b, A.Adapted b → (0:Coordinates) ∈ b.target → 0 < ρ b) ∧
    ∀ U : Passage.Box A, 2*U.r < ρ U.b →
      ∃ (B : MeasuredBox μ U) (β : ℝ), 0 < β ∧ Transverse.Weight (labels U ×ˢ labels U) β B.H

/-- A strong box about a prescribed center. -/
theorem at_center (h : Disks A μ) (p : M) :
    ∃ b : Box A.borelFlow, (∃ D : Rectangle A μ, D.Realizes b) ∧
      InChart A μ b ∧ p ∈ interior (place b '' parameters b) := by
  obtain ⟨ρ,hρ,g⟩ := h
  obtain ⟨U,hs,hz,hu⟩ := chart_at A hρ p
  obtain ⟨B,β,hβ,hw⟩ := g U hu
  let Q := central U
  let I' := closedBall (0:ℝ) (U.r/4)
  have hi : (0:ℝ) ∈ interior Q.origins.I :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (half_pos U.pos))
  have hsub : I' ⊆ interior Q.origins.I :=
    (closedBall_subset_ball (show U.r/4 < U.r/2 by linarith [U.pos])).trans
      (interior_maximal ball_subset_closedBall isOpen_ball)
  have ha : ∀ x ∈ Q.origins.I, ∀ y ∈ Q.origins.J, Q.origins.accessible x y :=
    fun _ hx _ hy => U.sides _ (Q.pair_labels hx hy)
  let D : Rectangle A μ := ⟨U,B,⟨β,hβ,hw⟩,Q,⟨_,hi⟩,⟨_,hi⟩,ha,I',isCompact_closedBall _ _,hsub⟩
  obtain ⟨b,hb,hc⟩ := D.realize
  refine ⟨b,⟨D,hb⟩,hc,?_⟩
  obtain ⟨hI,hJ,_,ho,_⟩ := hb
  have hx : (0:ℝ) ∈ interior b.I := by rw [hI]; exact hi
  have hy : (0:ℝ) ∈ interior b.J := by rw [hJ]; exact hi
  have ht : (0:ℝ) ∈ Ioo (-b.h) b.h := ⟨neg_lt_zero.mpr b.height,b.height⟩
  have he : place b (((0:ℝ),0),0) = p := by
    change A.act 0 (b.arc 0 0) = p
    rw [ho,A.zero]
    have hm : Q.origins.u 0 0 = 0 := by
      simp [Heights.u,Q,central,Heights.Window.heights,Circulation.Form.unstableOrigin]
    change D.Q.origins.oU 0 0 = p
    rw [Heights.oU,show D.Q.origins.u 0 0 = 0 from hm,A.zero]
    change U.b.symm 0 = p
    rw [← hz,U.b.left_inv hs]
  have hbox := open_box b rfl Q.origins hI hJ (fun x _ y _ => by rw [ho])
  exact he ▸ hbox _ hx _ hy _ ht

end Construction
end Flows.Anosov.Arcs
