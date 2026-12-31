module

public import Flows.Framework.Towers.BlockStructure

/-! # Iterates of a Young structure

A block of positive returns automatically satisfies the required
lower bounds. The count comparison transfers the estimates on
orbits, and word distortion gives a constant independent of length.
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
namespace YoungStructure
variable (T : YoungStructure ψ X Y ι) {k : ℕ}

/-- One-step data. Use any realization of the
original natural extension to witness convergence of prefixes. -/
noncomputable def blockData : BlockData ψ X Y ι where
  phase_borel := T.phase_borel
  separable := T.separable
  future := T.future
  past := T.past
  countable := T.countable
  symbols := T.symbols
  B := T.B
  b := T.b
  u := T.u
  stable_origin := T.stable_origin
  unstable_origin := T.unstable_origin
  shift := T.shift
  bounded := T.bounded
  origin := T.origin
  A := T.A
  F := T.F
  timeS := T.timeS
  timeU := T.timeU
  stable := T.stable
  returnS := T.returnS
  returnU := T.returnU
  clock := T.clock
  lam := T.lam
  ζ := T.ζ
  C := T.C
  exponent := T.exponent
  contract := T.contract
  regular := T.regular
  ν := T.ν
  mass := T.mass
  support := T.support
  q := T.q
  strips := T.strips
  distortion := T.distortion
  integrable := T.integrable
  start := T.start
  E := Classical.choice T.extension
  coding := T.coding _

/-- Bounds for positive returns. The lower
bound grows linearly and the contraction rate is raised to the
block length. -/
noncomputable def blockBounds (hk : 0 < k) : T.blockData.Bounds k where
  c := k * T.c
  positive := mul_pos (by exact_mod_cast hk) T.positive
  lower x hx := T.partialMap.elapsed_lower ((block_domain T.F T.A k x).mp hx)
  lowerU w y := by simpa only [List.length_ofFn,blockData] using word_lowerU T.lowerU (List.ofFn w) y
  rate := T.lam ^ k
  dominates := le_rfl
  strict := pow_lt_one₀ T.distortion.factor.le T.distortion.strict hk.ne'
  L := max T.C (distortionBound T.lam T.ζ T.C)
  constant := T.constant.trans (le_max_left _ _)
  regular := le_max_left _ _
  distortion := le_max_right _ _
  estimates := T.estimates.block T.distortion.factor.le T.distortion.strict
    T.distortion.constant (le_max_left _ _) hk rfl rfl (block_domain T.F T.A k)

/-- Iterated Young structure. The alphabet
consists of all words of the prescribed positive length. -/
noncomputable def iterate (hk : 0 < k) : YoungStructure ψ X Y (Fin k → ι) :=
  T.blockData.group hk (T.blockBounds hk)

/-- Remark 2.4 (Longer returns). The stable clock is the sum of
the original clocks and the departure strips are the full inverse
images parametrized by the words. -/
theorem iterate_data (hk : 0 < k) :
    (T.iterate hk).F = T.F^[k] ∧ (T.iterate hk).B.timeS = elapsed T.F T.B.timeS k ∧
    (T.iterate hk).B.shift = T.B.shift ∧ (T.iterate hk).ν = T.ν ∧
    (T.iterate hk).lam = T.lam ^ k ∧
    (∀ w, (T.iterate hk).A w = range (T.B.back (List.ofFn w))) ∧
    (T.ExponentialTail → (T.iterate hk).ExponentialTail) :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun w => T.strips.word_range (List.ofFn w),
    fun h => grouped_tail h hk⟩

end YoungStructure
end Flows.Framework
