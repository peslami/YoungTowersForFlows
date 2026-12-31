module

public import Flows.Framework.Suspension.ItineraryLimit
public import Flows.Framework.Suspension.PastGraph

/-! # Coding an invariant rectangle

The past decoder is a left inverse of the itinerary map almost
everywhere. Consequently it sends the natural extension measure
to the original rectangle measure, including both marginals.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.RectangleLaw
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {F : X → X} {A : ι → Set X}
    {R : X × Y → X × Y} {μ : Measure X} {ν : Measure Y} {m : Measure (X × Y)}
    {H : X × Y → ℝ} (D : RectangleLaw B F A R μ ν m H)

open Past Topology
variable [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] {q : ι → X → ℝ} {ζ lam : ℝ}
include D

/-- Coding of the rectangle. Convergence holds
simultaneously for all initial coordinates. No completeness of
the past space is required. -/
theorem coding (hx : BorelCoordinate X) (hy : BorelCoordinate Y)
    (hμ : μ univ = 1) (E : NaturalExtension B q F A μ ζ)
    (hc : StableContraction B lam) (y : Y) :
    ∃ π : (ℕ → ι) → Y, Measurable π ∧
      (∀ᵐ u ∂E.m.snd, ∀ v, Tendsto (fun n => B.prefix (pastWord u n) v) atTop (𝓝 (π u))) ∧
      MeasurePreserving (fun p => (p.1,π p.2)) E.m m ∧ MeasurePreserving π E.m.snd ν := by
  have hmass : m univ = 1 := by
    simpa using (D.fst.measure_preimage MeasurableSet.univ.nullMeasurableSet).trans hμ
  let _ : IsFiniteMeasure m := ⟨by rw [hmass]; exact ENNReal.one_lt_top⟩
  obtain ⟨x,_⟩ := nonempty_of_measure_ne_zero (hμ.trans_ne one_ne_zero)
  let _ : Nonempty ι := ⟨E.label x⟩
  let _ := hx.standard
  let _ := hy.standard
  let _ := hy.1
  let _ := hy.2.1
  obtain ⟨S,hs,hl,hr⟩ := inverse_return D.invariant D.injective
  have ht := D.itinerary_measure E hs.measurable hl
  have hu : MeasurePreserving (itinerary S E.label) m E.m.snd :=
    (show MeasurePreserving Prod.snd E.m E.m.snd from ⟨measurable_snd,rfl⟩).comp ht
  obtain ⟨π,hπ,hdec⟩ := hc.decoder y
  have hg : ∀ᵐ p ∂m, (itinerary S E.label p,p.2) ∈ StableContraction.graph B lam y :=
    (D.past_error hs hr E.strip hc).mono fun _ h => h y
  have he : ∀ᵐ p ∂m, π (itinerary S E.label p) = p.2 := hg.mono fun _ h => hdec _ _ h
  have hlim : ∀ᵐ u ∂E.m.snd, (u,π u) ∈ StableContraction.graph B lam y := by
    rw [← hu.map_eq]
    apply (ae_map_iff hu.measurable.aemeasurable
      (p := fun u => (u,π u) ∈ StableContraction.graph B lam y)
      ((measurable_id.prodMk hπ) (StableContraction.measurable_graph B lam y))).mpr
    filter_upwards [hg,he] with p hp h
    rwa [h]
  refine ⟨π,hπ,hlim.mono fun u h v => hc.change_start (hc.graph_limit h) v,?_,?_⟩
  · have hm : Measurable (fun p : X × (ℕ → ι) => (p.1,π p.2)) :=
      measurable_fst.prodMk (hπ.comp measurable_snd)
    refine ⟨hm,?_⟩
    rw [← ht.map_eq,Measure.map_map hm ht.measurable]
    exact ((MeasurePreserving.id m).congr (hm.comp ht.measurable)
      (he.mono fun _ h => Prod.ext rfl h.symm)).map_eq
  · refine ⟨hπ,?_⟩
    rw [← hu.map_eq,Measure.map_map hπ hu.measurable]
    exact (D.snd.congr (hπ.comp hu.measurable) (he.mono fun _ h => h.symm)).map_eq

end Flows.Framework.RectangleLaw
