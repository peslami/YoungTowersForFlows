module

public import Flows.Anosov.Equilibrium.AppendixSliceLifts

/-! # The iterated plaque integral in center labels -/

@[expose] public section
open Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U : Passage.Box A}


/-- The integral over strong plaques at fixed time.
At fixed stable label integrate first over the corresponding unstable arc, then
over the translated stable center. -/
def sliceIntegral (U : Passage.Box A) (φ : M → ℝ) (P c : ℝ) (S : Set Coordinates)
    (t : ℝ) (σ : Measure ℝ) (ν : ℝ → Measure ℝ) : ℝ≥0∞ :=
  let H := outer_origin U
  ∫⁻ y, ∫⁻ x, S.indicator (fun w : Coordinates =>
    ENNReal.ofReal (c * exp (A.omegaMinus φ P (A.act w.2 (H.oU 0 w.1.2))
      (A.act w.2 (H.oU w.1.1 w.1.2)) 0))) ((x,y),t) ∂ν y ∂σ

/-- Two changes of arc measure.
After the strong stable and strong unstable transports the full density appears. -/
theorem slice_integral (F : PlaqueFamily A φ P)
    (G : PlaqueFamily A.backward φ P)
    (hf : F.C = {D : LeafDistance A ℝ F.a | D.UnitLine})
    (hg : G.C = {D : LeafDistance A.backward ℝ G.a | D.UnitLine})
    (hφ : HolderControl φ α K) (hα : 0 < α)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ x, A.un (-t) x ≤ exp (-F.a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x, A.backward.un (-t) x ≤ exp (-F.a*t))
    (hb : ∀ t : ℝ, 0 ≤ t → ∀ x, A.backward.un (-t) x ≤ exp (-G.a*t))
    (D : A.LiftedArc F.a (labels U) (fun x => (outer_origin U).oU x 0))
    (E : A.backward.LiftedArc G.a (labels U) (fun y => (outer_origin U).oU 0 y))
    {t c : ℝ} (hc : 0 < c) (S : Set Coordinates)
    (T : A.backward.LiftedArc G.a (labels U) (fun y => A.act t ((outer_origin U).oU 0 y)))
    {ν : ℝ → Measure ℝ} (hν : SliceMeasures F U t ν) :
    sliceIntegral U φ P c S t (T.mass G.ha φ P G.r) ν =
      ∫⁻ y, ∫⁻ x, S.indicator (fun w => ENNReal.ofReal (strongDensity U φ P c w)) ((x,y),t)
        ∂D.mass F.ha φ P F.r ∂E.mass G.ha φ P G.r := by
  unfold sliceIntegral
  dsimp only
  rw [G.vertical_integral hg hφ hα hb E T]
  apply lintegral_congr_ae
  have hm : MeasurableSet (labels U) := measurableSet_closedBall
  filter_upwards [E.supported hm G.ha φ P G.r] with y hy
  obtain ⟨V,hV⟩ := hν y hy
  rw [hV,F.horizontal_integral hf hφ hα hu hs hy D V,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  by_cases hx : ((x,y),t) ∈ S
  · rw [indicator_of_mem hx,indicator_of_mem hx]
    simp only [strongDensity,exp_add,mul_assoc,ENNReal.ofReal_mul hc.le,
      ENNReal.ofReal_mul (exp_pos _).le]
    ac_rfl
  rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero,mul_zero]

end Flows.Anosov.Equilibrium
