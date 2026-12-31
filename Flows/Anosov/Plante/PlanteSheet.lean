module

public import Flows.Anosov.Plante.PlanteObstruction
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible

/-! # Lifting the original clock differences -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Flow.Plante.ClockAtlas
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    (F : ClockAtlas A ι)

/-- Sheet of a clock.
Use a distinct copy of the reals for the integration constants. -/
structure Sheet where
  value : ℝ

/-- Discrete sheet topology.
Regard the integration constants as discrete choices. -/
instance Sheet.topology : TopologicalSpace Sheet := ⊥
/-- Discreteness.
Use the chosen topology. -/
instance Sheet.discrete : DiscreteTopology Sheet := ⟨rfl⟩

/-- Bundle of primitives.
Modify the constant by the negative clock jump on each overlap. -/
def sheets : FiberBundleCore ι M Sheet where
  baseSet := F.U
  isOpen_baseSet := F.openU
  indexAt x := (F.covers x).choose
  mem_baseSet_at x := (F.covers x).choose_spec
  coordChange i j x r := ⟨r.value-F.jump i j x⟩
  coordChange_self := by rintro i x _ ⟨r⟩; simp [jump]
  continuousOn_coordChange := by
    rintro i j ⟨x,r⟩ hx
    apply ContinuousAt.continuousWithinAt
    have hc : ContinuousAt (fun z : M × Sheet => Sheet.mk (z.2.value-F.jump i j x)) (x,r) :=
      (continuous_of_discreteTopology (f := fun y : Sheet => Sheet.mk (y.value-F.jump i j x))).continuousAt.comp
        continuousAt_snd
    apply hc.congr
    filter_upwards [continuousAt_fst.tendsto.eventually ((F.box i).clock_difference
      (F.box j) (F.source hx.1.1) (F.source hx.1.2))] with y hy
    simp only [jump,hy]
  coordChange_comp := by
    rintro i j k x _ ⟨r⟩
    simp only [jump]
    congr 1
    ring

/-- Covering property.
Use the discrete fiber of the bundle. -/
theorem covering : IsCoveringMap F.sheets.proj :=
  IsFiberBundle.isCoveringMap (F := Sheet) fun x =>
    ⟨F.sheets.localTrivAt x,F.sheets.mem_localTrivAt_baseSet x⟩

/-- Reading on the bundle.
Include the integration constant in the local reading. -/
def value (z : F.sheets.TotalSpace) : ℝ :=
  (show Sheet from z.2).value + (F.box (F.sheets.indexAt z.1)).clock z.1

/-- Local expression of the reading.
The integration constant is locally fixed in each chart. -/
theorem local_value {i : ι} (z : F.sheets.TotalSpace) (hz : z.1 ∈ F.U i) :
    ∀ᶠ w in 𝓝 z, F.value w - F.value z =
      (F.box i).clock w.1 - (F.box i).clock z.1 := by
  have hs : z ∈ (F.sheets.localTriv i).source := hz
  have hc := ((F.sheets.localTriv i).toOpenPartialHomeomorph.continuousAt hs).snd
  filter_upwards [hc (isOpen_discrete _ |>.mem_nhds
    (mem_singleton ((F.sheets.localTriv i) z).2))] with w hw
  have he : ((F.sheets.localTriv i) w).2 = ((F.sheets.localTriv i) z).2 := hw
  have hv := congrArg Sheet.value he
  change (show Sheet from w.2).value - F.jump (F.sheets.indexAt w.1) i w.1 =
    (show Sheet from z.2).value - F.jump (F.sheets.indexAt z.1) i z.1 at hv
  unfold jump at hv
  unfold value
  linarith

variable {X : Type} [TopologicalSpace X]

/-- Primitive along a map.
Ask that differences locally equal the pulled back clock differences. -/
def Lifted (π : X → M) (b : X → ℝ) := ∀ x i, π x ∈ F.U i → ∀ᶠ y in 𝓝 x,
  b y - b x = (F.box i).clock (π y) - (F.box i).clock (π x)

/-- Primitive on a simply connected domain.
Lift the given map through the covering and use the reading on the bundle. -/
theorem primitive [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {π : X → M} (hπ : Continuous π) (x : X) : ∃ b : X → ℝ, F.Lifted π b := by
  let z : F.sheets.TotalSpace := ⟨π x,show Sheet from ⟨0⟩⟩
  obtain ⟨g,⟨_,hg⟩,_⟩ := F.covering.existsUnique_continuousMap_lifts ⟨π,hπ⟩ x z rfl
  have he (u : X) : (g u).1 = π u := congrFun hg u
  refine ⟨F.value ∘ g,fun u i hi => ?_⟩
  rw [← he u] at hi
  filter_upwards [(g.continuous.tendsto u).eventually (F.local_value (g u) hi)] with y hy
  rwa [he y,he u] at hy

end Flows.Anosov.Flow.Plante.ClockAtlas
