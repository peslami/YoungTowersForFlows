module

public import Flows.Anosov.Equilibrium.AppendixStripRead
public import Flows.Anosov.Equilibrium.AppendixLocalData

/-! # Restricting the local product formula to a transverse disk -/

@[expose] public section
open Set Metric MeasureTheory Real Flows.Framework
noncomputable section
namespace Flows.Anosov.Equilibrium
open Transverse Relative Visits Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    {A : Flow M} {μ : Measure M} {U : Passage.Box A} {φ : M → ℝ} {P c α K : ℝ}
    {ν σ : Measure ℝ}

/-- Density in strong coordinates.
Keep the backward translation, unstable displacement, forward translation
and weak stable shift separate. -/
def strongDensity (U : Passage.Box A) (φ : M → ℝ) (P c : ℝ) (w : Coordinates) :=
  let H := outer_origin U
  let p := H.oU w.1.1 0
  let q := H.oU 0 w.1.2
  let z := H.oU w.1.1 w.1.2
  let t := w.2
  c * exp (A.omegaMinus φ P q (A.act t q) t +
    A.omegaMinus φ P (A.act t q) (A.act t z) 0 +
    A.omegaPlus φ P z (A.act t z) t + A.omegaPlus φ P p z (-H.D w.1.1 w.1.2))

/-- Local product in strong coordinates.
Use the two center arcs as labels and flow along the unstable origin. -/
def StrongProduct (μ : Measure M) (U : Passage.Box A) (φ : M → ℝ) (P c : ℝ)
    (ν σ : Measure ℝ) :=
  let H := outer_origin U
  ∀ S : Set Coordinates, MeasurableSet S → MapsTo Prod.fst S (labels U ×ˢ labels U) →
    MapsTo (shiftHeight (Function.uncurry H.u)) S U.b.target →
    μ ((fun z : Coordinates => A.act z.2 (H.oU z.1.1 z.1.2)) '' S) =
      ∫⁻ z in S, ENNReal.ofReal (strongDensity U φ P c z) ∂(ν.prod σ).prod volume

/-- Restriction to the disk.
Choose the radius before the potential, the measures and the pressure.
The time coordinate in the integral need not start at the strong origin. -/
theorem restrict_product {b : Chart M} (hb : A.Adapted b) (hz : (0 : Coordinates) ∈ b.target) :
    ∃ δ > 0, ∀ U : Passage.Box A, U.b = b → 2*U.r < δ →
      ∀ (μ : Measure M) (m : Measure (ℝ × ℝ)) (ν σ : Measure ℝ)
        [IsFiniteMeasure ν] [IsFiniteMeasure σ] (φ : M → ℝ) (P c α K : ℝ),
      InBox μ U.b m → StrongProduct μ U φ P c ν σ → 0 < c →
      HolderControl φ α K → (0 < α ∧ α ≤ 1) →
      let H := outer_origin U
      let f := transverseDensity A φ P c (fun x : ℝ × ℝ => H.oU x.1 0)
        (fun x => H.oU 0 x.2) (Function.uncurry H.oU) (fun x => -H.D x.1 x.2)
      ∃ β a C R : ℝ, PlaqueCoordinates A (labels U ×ˢ labels U)
        (fun x => H.oU x.1 0) (fun x => H.oU 0 x.2) (Function.uncurry H.oU)
        (fun x => -H.D x.1 x.2) β a C 4 R ∧
      m.restrict (labels U ×ˢ labels U) =
        ((ν.prod σ).restrict (labels U ×ˢ labels U)).withDensity
          (fun x => ENNReal.ofReal (f x)) := by
  obtain ⟨δ,hδ,g⟩ := outer_coordinates hb hz
  refine ⟨δ,hδ,?_⟩
  intro U hu hd μ m ν σ _ _ φ P c α K hi h hc hφ hα H f
  obtain ⟨β,a,C,R,G⟩ := g U hu hd
  obtain ⟨η,hη,hw⟩ := transverse_weight (U := labels U ×ˢ labels U) A hφ hα G.exponent G.rate
  have hf : Weight (labels U ×ˢ labels U) η f := hw P c hc _ _ _ _ _ _ _ G
  refine ⟨β,a,C,R,G,read_density H hi hf hη.1 U.pos ?_ ?_⟩
  · intro w hw
    apply U.outer
    rw [mem_closedBall,Prod.dist_eq]
    refine max_le (label_square (U := U) hw.1.1 hw.1.2) ?_
    change dist w.2 (0:ℝ) ≤ _
    rw [Real.dist_eq,sub_zero,abs_of_pos hw.2.1]
    linarith [hw.2.2,U.pos]
  intro S hs hl ht
  rw [h S hs hl ht]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with w hw
  have he := product_cancellation (G.unstable w.1 (hl hw)) hφ hα.1 G.rate G.radius
    (H.oU w.1.1 0) P (-H.D w.1.1 w.1.2) w.2
  exact congrArg (fun t => ENNReal.ofReal (c * exp t)) he

end Flows.Anosov.Equilibrium
