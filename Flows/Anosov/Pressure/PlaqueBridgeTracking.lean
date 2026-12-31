module

public import Flows.Anosov.Equilibrium.GibbsEntropyTracking
public import Flows.Anosov.Pressure.PlaqueBridgeLabels

/-! # Late tracking along one weak stable plaque -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a δ ε : ℝ} {D : LeafDistance A ℝ a} {U : Passage.Box A}
open Flows.Anosov.Equilibrium

/-- Late tracking without a time shift.
Choose a small height interval before taking the large time limit. -/
theorem near_projection_heights {z : M} (hz : z ∈ U.core) (he : U.b z = 0) (hε : 0 < ε) :
    ∃ L > 0, ∃ W : Set M, IsOpen W ∧ z ∈ W ∧ W ⊆ U.core ∧
      (∀ y ∈ W, |(outer_origin U).unstableHeight y| < 1 ∧ |(outer_origin U).stableHeight y| < ε/2/L) ∧
      ∀ᶠ t : ℝ in atTop, ∀ y ∈ W,
        dist (A.act t y) (A.act t ((outer_origin U).oU (U.b y).1.1 0)) < ε := by
  let H := outer_origin U
  obtain ⟨b,R,hb,hR,h⟩ := projection_tracks U
  obtain ⟨L,hL,hl⟩ := A.orbit_speed
  have hi : labels U ∈ 𝓝 (0:ℝ) := closedBall_mem_nhds _ (by linarith [U.pos])
  have hj : H.I ×ˢ H.J ∈ 𝓝 (U.b z).1 := by rw [he]; exact prod_mem_nhds hi hi
  have hc := U.b.continuousAt hz.1
  obtain ⟨hs,hu,_⟩ := H.borel_origins ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have h₁ : ContinuousAt H.unstableHeight z :=
    hc.snd.sub ((hu.continuousAt hj).comp (f := fun x => (U.b x).1) hc.fst)
  have h₂ : ContinuousAt H.stableHeight z :=
    hc.snd.sub ((hs.continuousAt hj).comp (f := fun x => (U.b x).1) hc.fst)
  have h₃ : H.unstableHeight z = 0 := by
    simp [Heights.unstableHeight,he,H,outer_origin,disk_origin,Heights.u,Circulation.Form.unstableOrigin]
  have h₄ : H.stableHeight z = 0 := by
    simp [Heights.stableHeight,he,H,outer_origin,disk_origin,Heights.s,Circulation.Form.stableOrigin]
  have hw : ∀ᶠ y in 𝓝 z, y ∈ U.core ∧ |H.unstableHeight y| < 1 ∧ |H.stableHeight y| < ε/2/L :=
    (U.open_core.eventually_mem hz).and
      ((h₁.abs.eventually (gt_mem_nhds (by simp [h₃]))).and
        (h₂.abs.eventually (gt_mem_nhds (by simp only [h₄,abs_zero]; positivity))))
  obtain ⟨W,hw',ho,hz'⟩ := _root_.mem_nhds_iff.mp hw
  refine ⟨L,hL,W,ho,hz',fun _ hx => (hw' hx).1,fun _ hx => (hw' hx).2,?_⟩
  obtain ⟨T,hT,hT'⟩ := contraction_time hb R (half_pos hε)
  filter_upwards [eventually_ge_atTop T] with t ht
  intro y hy
  obtain ⟨hy',hu',hs'⟩ := hw' hy
  let x := H.oU (U.b y).1.1 0
  have ht' := (h y hy' hu'.le t (hT.trans ht)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hb.le))) hR)
  have hi' := hl x (t+H.stableHeight y) t
  rw [add_sub_cancel_left] at hi'
  rw [mul_comm] at hT'
  exact (dist_triangle _ (A.act (t+H.stableHeight y) x) _).trans_lt
    ((add_lt_add (ht'.trans_lt hT') (hi'.trans_lt ((lt_div_iff₀' hL).mp hs'))).trans_eq
      (add_halves ε))

/-- Late tracking inside a neighborhood. -/
theorem near_projection {z : M} (hz : z ∈ U.core) (he : U.b z = 0) (hε : 0 < ε) :
    ∃ W : Set M, IsOpen W ∧ z ∈ W ∧ W ⊆ U.core ∧
      ∀ᶠ t : ℝ in atTop, ∀ y ∈ W,
        dist (A.act t y) (A.act t ((outer_origin U).oU (U.b y).1.1 0)) < ε := by
  obtain ⟨_,_,W,ho,hz',hs,_,h⟩ := near_projection_heights hz he hε
  exact ⟨W,ho,hz',hs,h⟩

end Flows.Anosov.Flow.LeafDistance
