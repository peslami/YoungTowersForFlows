module

public import Flows.Anosov.Equilibrium.AppendixSliceIntegral

/-! # From the weak stable plaque to strong coordinates -/

@[expose] public section
open Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U : Passage.Box A}


/-- Product integral with the weak stable center plaque.
Translate the stable center by time t and integrate its strong plaque integral in t.
The formula must hold for every arclength lift of each arc. -/
def CenterProduct [MeasurableSpace M] (μ : Measure M) (U : Passage.Box A)
    (F : PlaqueFamily A φ P) (G : PlaqueFamily A.backward φ P) (c : ℝ) :=
  let H := outer_origin U
  ∀ (T : ∀ t : ℝ, A.backward.LiftedArc G.a (labels U) (fun y => A.act t (H.oU 0 y)))
    (ν : ℝ → ℝ → Measure ℝ), (∀ t, SliceMeasures F U t (ν t)) →
    ∀ S : Set Coordinates, MeasurableSet S → MapsTo Prod.fst S (labels U ×ˢ labels U) →
    MapsTo (shiftHeight (uncurry H.u)) S U.b.target →
    μ ((fun z : Coordinates => A.act z.2 (H.oU z.1.1 z.1.2)) '' S) =
      ∫⁻ t, sliceIntegral U φ P c S t ((T t).mass G.ha φ P G.r) (ν t)

/-- Reordering the strong product.
Use the continuous density on the prescribed set and extend by zero. -/
theorem strong_iterated {c : ℝ} (hφ : HolderControl φ α K) (hα : 0 < α)
    (ν σ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {S : Set Coordinates} (hs : MeasurableSet S)
    (hl : MapsTo Prod.fst S (labels U ×ˢ labels U)) :
    (∫⁻ z in S, ENNReal.ofReal (strongDensity U φ P c z) ∂(ν.prod σ).prod volume) =
      ∫⁻ t, ∫⁻ y, ∫⁻ x, S.indicator (fun z => ENNReal.ofReal (strongDensity U φ P c z))
        ((x,y),t) ∂ν ∂σ := by
  classical
  let w := S.indicator (fun z => ENNReal.ofReal (strongDensity U φ P c z))
  have hm : Measurable w :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (strong_continuous hφ hα hl)).measurable_piecewise continuousOn_const hs
  rw [← lintegral_indicator hs,lintegral_prod_symm' w hm]
  exact lintegral_congr (fun t =>
    lintegral_prod_symm' (fun z => w (z,t)) (hm.comp (measurable_id.prodMk measurable_const)))

/-- Center plaque formula in strong coordinates.
Both product descriptions have the same normalizing constant. -/
theorem center_product_iff [MeasurableSpace M] (μ : Measure M)
    (F : PlaqueFamily A φ P)
    (G : PlaqueFamily A.backward φ P)
    (hf : F.C = {D : LeafDistance A ℝ F.a | D.UnitLine})
    (hg : G.C = {D : LeafDistance A.backward ℝ G.a | D.UnitLine})
    (hφ : HolderControl φ α K) (hα : 0 < α)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ x, A.un (-t) x ≤ exp (-F.a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x, A.backward.un (-t) x ≤ exp (-F.a*t))
    (hb : ∀ t : ℝ, 0 ≤ t → ∀ x, A.backward.un (-t) x ≤ exp (-G.a*t))
    (D : A.LiftedArc F.a (labels U) (fun x => (outer_origin U).oU x 0))
    (E : A.backward.LiftedArc G.a (labels U) (fun y => (outer_origin U).oU 0 y))
    {c : ℝ} (hc : 0 < c) :
    CenterProduct μ U F G c ↔ StrongProduct μ U φ P c
      (D.mass F.ha φ P F.r) (E.mass G.ha φ P G.r) := by
  have hD := finite_center F hf hφ hα D
  have hE : IsFiniteMeasure (E.mass G.ha φ P G.r) := by
    obtain ⟨l,L,hl⟩ := second_chart E.line E.cont E.eq
    have he : E.D ∈ G.C := hg.symm ▸ E.line
    exact (G.mass.projection hφ hα G.hr G.translated G.hτ he (E.line.arc G.ha) hl).1
  constructor
  · intro h S hm hl ht
    choose ν hν using slice_measures F U hu
    let T := fun t => (stable_lift G hb E t).some
    rw [h T ν hν S hm hl ht,strong_iterated hφ hα _ _ hm hl]
    exact lintegral_congr (fun t => slice_integral F G hf hg hφ hα hu hs hb D E hc S (T t) (hν t))
  intro h T ν hν S hm hl ht
  rw [h S hm hl ht,strong_iterated hφ hα _ _ hm hl]
  exact lintegral_congr (fun t => (slice_integral F G hf hg hφ hα hu hs hb D E hc S (T t) (hν t)).symm)

end Flows.Anosov.Equilibrium
