module

public import Flows.Framework.Cancellation.PairChoice

/-! # Endpoint measures for a common replacement -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
open Boxes
variable {D : Boxes.Data X Y} {Z : Set X} {W : Set (X → ℝ≥0∞)}
    {C α β b r : ℝ} {x z : X} {y v : ℕ → ι}
variable {B : Boxes.Data X (ℕ → ι)} {p : (X × X) × (ℕ → ι)}

open ProbabilityTheory

/-- Endpoint projection.
The first endpoint corresponds to false and the second
to true. Both use the same past. -/
def pairEndpoint (j : Bool) (p : (X × X) × (ℕ → ι)) :=
  (if j then p.1.2 else p.1.1,p.2)

omit [MetricSpace X] in
/-- Measurable endpoint projections.
Each projection takes two coordinates of the triple. -/
theorem measurable_pairEndpoint (j : Bool) :
    Measurable (pairEndpoint (X := X) (ι := ι) j) := by
  cases j
  · exact (measurable_fst.comp measurable_fst).prodMk measurable_snd
  exact (measurable_snd.comp measurable_fst).prodMk measurable_snd

/-- Endpoint comparison at a fixed pair.
Pushing the common measure to either endpoint gives at most
the full replacement measure there. -/
theorem pairChoice_endpoint (hg : Geometry T.ν V.E.m.snd Z W C α r B)
    (p : (X × X) × (ℕ → ι)) (j : Bool) :
    (V.pairChoice B p).map (Prod.mk (pairEndpoint j p).1) ≤
      V.replacePast B (pairEndpoint j p) := by
  have hm : Measurable (Prod.mk (pairEndpoint j p).1 : (ℕ → ι) → X × (ℕ → ι)) :=
    measurable_const.prodMk measurable_id
  by_cases h : ∃ P ∈ B.boxes, p ∈ sameBox P
  · obtain ⟨P,hp,hx⟩ := h
    have he : pairEndpoint j p ∈ P.1 ×ˢ P.2 := by
      cases j
      · exact ⟨hx.1.1,hx.2⟩
      exact ⟨hx.1.2,hx.2⟩
    rw [V.pairChoice_inside hg hp hx,V.replacePast_inside hg hp he]
    apply Measure.map_mono _ hm
    have hl := V.commonPast_le (hg.measurable P hp).2 p.1.1 p.1.2
    cases j
    · exact hl.1
    exact hl.2
  rw [V.pairChoice_else h]
  split
  next ho =>
    have he : pairEndpoint j p ∉ B.covered := by
      cases j
      · exact ho.1
      exact ho.2
    rw [Measure.map_dirac' hm,V.replacePast_outside he]
    exact le_rfl
  rw [Measure.map_zero]
  exact bot_le

/-- Kernel of common pasts.
The kernel keeps the initial pair available when a new
past is integrated, including for variable height shifts. -/
def pairKernel (hg : Geometry T.ν V.E.m.snd Z W C α r B) :
    Kernel ((X × X) × (ℕ → ι)) (ℕ → ι) :=
  ⟨V.pairChoice B,V.measurable_pairChoice hg⟩

/-- Finite kernel.
Use the common mass bound uniformly in the pair. -/
instance pairKernel_finite (hg : Geometry T.ν V.E.m.snd Z W C α r B) :
    IsFiniteKernel (V.pairKernel hg) :=
  ⟨1,ENNReal.one_lt_top,V.pairChoice_mass hg⟩

/-- Replaced pair.
Retain both futures and replace their past by the final
coordinate of the extended space. -/
def replacedPair (q : ((X × X) × (ℕ → ι)) × (ℕ → ι)) := (q.1.1,q.2)

omit [MetricSpace X] in
/-- Measurability after replacement.
The new triple is obtained by projection. -/
theorem measurable_replacedPair : Measurable (replacedPair (X := X) (ι := ι)) :=
  (measurable_fst.comp measurable_fst).prodMk measurable_snd

/-- Integrated endpoint comparison.
The incoming pair measure is arbitrary. No domination by a
product of the two endpoint measures is needed. -/
theorem replaced_endpoint (hg : Geometry T.ν V.E.m.snd Z W C α r B)
    (n : Measure ((X × X) × (ℕ → ι))) [SFinite n] (j : Bool) :
    ((n.compProd (V.pairKernel hg)).map replacedPair).map (pairEndpoint j) ≤
      (n.map (pairEndpoint j)).bind (V.replacePast B) := by
  have hp := measurable_pairEndpoint (X := X) (ι := ι) j
  have hm := V.measurable_replacePast hg
  apply Measure.le_iff.mpr
  intro S hs
  rw [Measure.map_apply hp hs,Measure.map_apply measurable_replacedPair (hp hs),
    Measure.compProd_apply (measurable_replacedPair (hp hs)),
    Measure.bind_map hp.aemeasurable hm.aemeasurable,
    Measure.bind_apply hs (f := fun a => V.replacePast B (pairEndpoint j a)) (hm.comp hp).aemeasurable]
  apply lintegral_mono
  intro q
  have he := V.pairChoice_endpoint hg q j S
  rw [Measure.map_apply (f := Prod.mk (pairEndpoint j q).1) (measurable_const.prodMk measurable_id) hs] at he
  exact he

end
end Flows.Framework.YoungStructure.Realization
