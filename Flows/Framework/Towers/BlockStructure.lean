module

public import Flows.Framework.Towers.BlockData

/-! # The Young structure for positive blocks

The grouped construction retains the two original origins, the
shift, the coordinate spaces and the future measure.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
open Topology
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace ι] {ψ : BorelFlow M}
namespace BlockData
variable (D : BlockData ψ X Y ι) {k : ℕ}

/-- Young structure of a block. The grouped
weight is the product along the inverse word. The fixed extension
before grouping determines coding for every grouped extension. -/
noncomputable def group (hk : 0 < k) (h : D.Bounds k) :
    YoungStructure ψ X Y (Fin k → ι) := by
  let _ := D.countable
  let _ := D.symbols
  let _ : Nonempty ι := ⟨D.E.label (Classical.choose
    (nonempty_of_measure_ne_zero (D.mass.trans_ne one_ne_zero)))⟩
  let _ : IsFiniteMeasure D.ν := ⟨by rw [D.mass]; exact ENNReal.one_lt_top⟩
  have d := D.distortion.block D.F hk h.distortion
  exact {
    phase_borel := D.phase_borel
    separable := D.separable
    future := D.future
    past := D.past
    countable := inferInstance
    symbols := inferInstance
    B := D.B.block D.F k
    b := D.b
    u := D.u
    stable_origin := D.stable_origin
    unstable_origin := D.unstable_origin
    shift := D.shift
    bounded := D.bounded
    origin := D.origin
    A := blockStrip D.F D.A k
    F := D.F^[k]
    c := h.c
    positive := h.positive
    lower := h.lower
    lowerU := h.lowerU
    timeS := measurable_elapsed D.strips.invariant.measurable D.timeS k
    timeU := fun w => BranchData.wordTime_measurable D.stable D.timeU (List.ofFn w)
    stable := fun w => BranchData.prefix_measurable D.stable (List.ofFn w)
    returnS := fun w x hx y => by
      simpa only [List.length_ofFn,BranchData.block] using
        word_returnS D.returnS (List.ofFn w) x hx y
    returnU := fun w x hx y => by
      simpa only [List.length_ofFn,BranchData.block] using
        word_returnU D.returnU (List.ofFn w) x hx y
    clock := fun w x hx y => by
      simpa only [List.length_ofFn,BranchData.block] using
        word_clock D.clock (List.ofFn w) x hx y
    lam := h.rate
    ζ := D.ζ
    C := h.L
    exponent := D.exponent
    constant := h.constant
    contract := fun w y v => by
      have he := BranchData.prefix_contract D.distortion.factor.le D.contract (List.ofFn w) y v
      rw [List.length_ofFn] at he
      exact he.trans (mul_le_mul_of_nonneg_right h.dominates dist_nonneg)
    regular := fun x x' y => (D.regular x x' y).trans
      (mul_le_mul_of_nonneg_right h.regular (Real.rpow_nonneg dist_nonneg _))
    estimates := h.estimates
    ν := D.ν
    mass := D.mass
    support := D.support
    q := blockWeight D.B D.q k
    strips := D.strips.block k
    distortion := ⟨d.diameter,d.positive,d.factor.trans_le h.dominates,h.strict,d.exponent,
      d.constant,fun w x y => (d.contracts w x y).trans
        (mul_le_mul_of_nonneg_right h.dominates dist_nonneg),d.logs⟩
    integrable := elapsed_integrable D.strips.invariant D.integrable k
    start := D.start
    coding := fun G => D.E.blocks_coding G hk D.coding }

end BlockData
end Flows.Framework
