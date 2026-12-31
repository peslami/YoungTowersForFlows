module

public import Flows.Anosov.Equilibrium.AppendixOverlapCost

/-! # Change of a center measure on overlapping boxes -/

@[expose] public section
open Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U V : Passage.Box A}



/-- Change of both center measures.
Integrate first in the unstable label, keeping the stable label fixed. -/
theorem BoxOverlap.integral (B : BoxOverlap U V) (F : PlaqueFamily A φ P)
    (G : PlaqueFamily A.backward φ P)
    (hf : F.C = {D : LeafDistance A ℝ F.a | D.UnitLine})
    (hg : G.C = {D : LeafDistance A.backward ℝ G.a | D.UnitLine})
    (hφ : HolderControl φ α K) (hα : 0 < α)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ x, A.un (-t) x ≤ exp (-F.a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x, A.backward.un (-t) x ≤ exp (-F.a*t))
    (hv : ∀ t : ℝ, 0 ≤ t → ∀ x, A.un (-t) x ≤ exp (-G.a*t))
    (hb : ∀ t : ℝ, 0 ≤ t → ∀ x, A.backward.un (-t) x ≤ exp (-G.a*t))
    (D : A.LiftedArc F.a (labels U) (fun x => (outer_origin U).oU x 0))
    (E : A.backward.LiftedArc G.a (labels U) (fun y => (outer_origin U).oU 0 y))
    (D' : A.LiftedArc F.a (labels V) (fun x => (outer_origin V).oU x 0))
    (E' : A.backward.LiftedArc G.a (labels V) (fun y => (outer_origin V).oU 0 y))
    (w : ℝ → ℝ → ℝ≥0∞) :
    (∫⁻ y in B.Y.f '' B.Y.I, ∫⁻ x in B.X.f '' B.X.I,
      ENNReal.ofReal (exp (boxLog V φ P x y)) * w x y ∂D'.mass F.ha φ P F.r ∂E'.mass G.ha φ P G.r) =
      ∫⁻ y in B.Y.I, ∫⁻ x in B.X.I, ENNReal.ofReal (exp (boxLog U φ P x y)) *
        w (B.X.f x) (B.Y.f y) ∂D.mass F.ha φ P F.r ∂E.mass G.ha φ P G.r := by
  have hm := F.mass
  have hn := G.mass
  rw [hf] at hm
  rw [hg] at hn
  have hi : IsCompact (labels U) := isCompact_closedBall _ _
  have hj : IsCompact (labels V) := isCompact_closedBall _ _
  obtain ⟨L,_,hl,hk⟩ := B.bounded
  obtain ⟨R,_,hR,_,hx,_⟩ := B.tracks hu hs
  obtain ⟨_,S,_,hS,_,hy⟩ := B.tracks hv hb
  rw [E.image_integral E' hn hφ hα G.hr hb G.hτ B.Y.interval B.Y.compact hi hj
    B.Y.inside B.Y.cont B.Y.inj B.Y.into B.Y.shift
    (fun y hy => (le_abs_self _).trans (hk y hy)) hS hy]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem B.Y.compact.measurableSet] with y hy'
  rw [D.image_integral D' hm hφ hα F.hr hu F.hτ B.X.interval B.X.compact hi hj
    B.X.inside B.X.cont B.X.inj B.X.into B.X.shift
    (fun x hx => (le_abs_self _).trans (hl x hx)) hR hx,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem B.X.compact.measurableSet] with x hx'
  rw [← B.cost hφ hα F.ha hu hs P hx' hy']
  simp only [LabelChange.forward,LabelChange.reverse,exp_add,mul_assoc,
    ENNReal.ofReal_mul (exp_pos _).le]
  ac_rfl

end Flows.Anosov.Equilibrium
