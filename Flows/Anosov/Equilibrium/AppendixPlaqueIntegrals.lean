module

public import Flows.Anosov.Equilibrium.AppendixLiftedIntegral

/-! # Integration on strong plaques in a flow box -/

@[expose] public section
open Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K y t : ℝ} {U : Passage.Box A}

/-- Strong unstable integration.
For the fixed stable label and time, transport from the center arc in a single step.
Split the shift into the negative circuit time and the final translation. -/
theorem PlaqueFamily.horizontal_integral (F : PlaqueFamily A φ P)
    (hf : F.C = {D : LeafDistance A ℝ F.a | D.UnitLine})
    (hφ : HolderControl φ α K) (hα : 0 < α)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ x, A.un (-t) x ≤ exp (-F.a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x, A.backward.un (-t) x ≤ exp (-F.a*t))
    (hy : y ∈ labels U)
    (D : A.LiftedArc F.a (labels U) (fun x => (outer_origin U).oU x 0))
    (E : A.LiftedArc F.a (labels U) (fun x => A.act t ((outer_origin U).oU x y)))
    (w : ℝ → ℝ≥0∞) :
    let H := outer_origin U
    (∫⁻ x, w x ∂E.mass F.ha φ P F.r) =
      ∫⁻ x, ENNReal.ofReal (exp (A.omegaPlus φ P (H.oU x y) (A.act t (H.oU x y)) t +
        A.omegaPlus φ P (H.oU x 0) (H.oU x y) (-H.D x y))) * w x ∂D.mass F.ha φ P F.r := by
  intro H
  have hm := F.mass
  rw [hf] at hm
  have hi : IsCompact (labels U) := isCompact_closedBall _ _
  have hc : ContinuousOn (fun x => -H.D x y + t) (labels U) := by
    have he := (Records.continuous_D H (hi.prod hi)).comp
      (f := fun x => (x,y)) (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h,hy⟩)
    exact he.neg.add continuousOn_const
  obtain ⟨R,hR,h⟩ := adapted_tracking U hu hs
  obtain ⟨S,hS,k⟩ := shifted_tracking A F.a hR.le t
  have hl (x) (hx : x ∈ labels U) : -H.D x y + t ≤ 4 + t :=
    add_le_add_left ((neg_le_abs _).trans (outer_times hx hy).2) _
  rw [D.integral E hm hφ hα F.hr hu F.hτ
    (convex_iff_ordConnected.mp (convex_closedBall _ _)) hi hc hl hS
    (fun x hx => k _ _ _ (h x hx y hy).1) w]
  apply lintegral_congr_ae
  filter_upwards [D.supported hi.measurableSet F.ha φ P F.r] with x hx
  have he := (h x hx y hy).1.cocycle (A.tracks_act _ t F.a) hφ hα F.ha hR.le le_rfl P
  rw [add_comm (A.omegaPlus _ _ _ _ t),← he]

/-- Strong stable integration.
The translation by time t is the translation by minus t in the reversed flow. -/
theorem PlaqueFamily.vertical_integral (F : PlaqueFamily A.backward φ P)
    (hf : F.C = {D : LeafDistance A.backward ℝ F.a | D.UnitLine})
    (hφ : HolderControl φ α K) (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x, A.backward.un (-t) x ≤ exp (-F.a*t))
    (D : A.backward.LiftedArc F.a (labels U) (fun y => (outer_origin U).oU 0 y))
    (E : A.backward.LiftedArc F.a (labels U) (fun y => A.act t ((outer_origin U).oU 0 y)))
    (w : ℝ → ℝ≥0∞) :
    let H := outer_origin U
    (∫⁻ y, w y ∂E.mass F.ha φ P F.r) =
      ∫⁻ y, ENNReal.ofReal (exp (A.omegaMinus φ P (H.oU 0 y) (A.act t (H.oU 0 y)) t)) *
        w y ∂D.mass F.ha φ P F.r := by
  intro H
  have hm := F.mass
  rw [hf] at hm
  refine D.integral E hm hφ hα F.hr hs F.hτ
    (convex_iff_ordConnected.mp (convex_closedBall _ _)) (isCompact_closedBall _ _)
    (continuousOn_const (c := -t)) (fun _ _ => le_rfl) le_rfl ?_ w
  intro y _
  simpa only [backward_act,neg_neg] using A.backward.tracks_act (H.oU 0 y) (-t) F.a

end Flows.Anosov.Equilibrium
