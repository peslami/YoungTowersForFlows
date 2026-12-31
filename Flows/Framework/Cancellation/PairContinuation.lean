module

public import Flows.Framework.Cancellation.PairPasts

/-! # Common pasts through consecutive inverse returns -/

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

/-- Admissibility under continuation.
Require admissibility after every finite continuation of
the futures and every finite deletion from the past. -/
def PairReady (D : Boxes.Data X Y) (C b β r : ℝ) (x z : X) (y : ℕ → ι) : Prop :=
  ∀ (w : List ι) (k : ℕ),
    V.PairPast D C b β r (T.B.back w x) (T.B.back w z) (tail^[k] y)

/-- Full set along a prescribed pair.
The countable intersection is taken for each pair satisfying
the continuation hypothesis, including singular pairs. -/
theorem pairReady_ae (hg : Geometry T.ν V.stableMeasure Z W C α r D)
    (h : Follows T.B V.stableMeasure D C b β r x z) :
    ∀ᵐ y ∂V.E.m.snd, V.PairReady D C b β r x z y := by
  let _ := T.countable
  exact ae_all_iff.mpr fun w => ae_all_iff.mpr fun k =>
    (V.E.shift.iterate k).quasiMeasurePreserving.ae (V.pairPast_ae hg (h w))

variable {V : T.Realization}

/-- Current estimates.
Use the empty continuation and no deletion. -/
theorem PairReady.now (h : V.PairReady D C b β r x z y) :
    V.PairPast D C b β r x z y := h [] 0

/-- One inverse branch.
Prepend its symbol to each continuation and increase the
number of deletions by one. -/
theorem PairReady.next (h : V.PairReady D C b β r x z y) :
    V.PairReady D C b β r (T.B.inverse (y 0) x) (T.B.inverse (y 0) z) (tail y) :=
  fun w k => h (y 0 :: w) (k+1)

/-- Continuation of the geometric hypotheses.
Both futures take the branch indexed by the same symbol. -/
theorem follows_next (h : Follows T.B V.stableMeasure D C b β r x z) (i : ι) :
    Follows T.B V.stableMeasure D C b β r (T.B.inverse i x) (T.B.inverse i z) :=
  fun w => h (i :: w)

/-- Permitted inverse step.
The replacement past determines the branch applied to
both futures. Record the estimates needed for iteration. -/
structure PairStep (V : T.Realization) (D : Boxes.Data X Y) (C b β r : ℝ)
    (x z : X) (y v : ℕ → ι) : Prop where
  follows : Follows T.B V.stableMeasure D C b β r (T.B.inverse (v 0) x) (T.B.inverse (v 0) z)
  ready : V.PairReady D C b β r (T.B.inverse (v 0) x) (T.B.inverse (v 0) z) (tail v)
  gauge : D.gauge (T.B.inverse (v 0) x) (T.B.inverse (v 0) z) (V.π (tail v)) ≤
    ENNReal.ofReal b * D.gauge x z (V.π y) + ENNReal.ofReal (C * r ^ (1 + 2*β))
  phase : magnitude T.B.shift x z (V.π y) (V.π v) ≤ ENNReal.ofReal C * D.gauge x z (V.π y)

/-- Unchanged past.
This covers the initial returns as well as later steps
at which neither endpoint is covered. -/
theorem PairReady.keep (h : V.PairReady D C b β r x z y)
    (hf : Follows T.B V.stableMeasure D C b β r x z) :
    V.PairStep D C b β r x z y y := by
  refine ⟨follows_next hf _,h.next,h.now.strip,?_⟩
  simp [magnitude,displacement]

/-- Common replacement.
Any replacement measure absolutely continuous with respect
to the past marginal and supported in the box gives permitted
steps almost everywhere. -/
theorem PairReady.replace (h : V.PairReady D C b β r x z y)
    (hg : Geometry T.ν V.stableMeasure Z W C α r D)
    (hf : Follows T.B V.stableMeasure D C b β r x z)
    {P : Set X × Set Y} (hp : P ∈ D.boxes) (hx : x ∈ P.1) (hz : z ∈ P.1)
    (hy : V.π y ∈ P.2) {m : Measure (ℕ → ι)} (hm : m ≪ V.E.m.snd)
    (hs : ∀ᵐ v ∂m, V.π v ∈ P.2) :
    ∀ᵐ v ∂m, V.PairStep D C b β r x z y v := by
  filter_upwards [hm.ae_le (V.pairReady_ae hg hf),
    hm.ae_le (h.now.change P hp hx hz hy),hs] with v hv he hv'
  exact ⟨follows_next hf _,hv.next,(he hv').2,(he hv').1⟩

end
end Flows.Framework.YoungStructure.Realization
