module

public import Flows.Framework.Towers.BlockCoding
public import Flows.Framework.Towers.YoungExtension

/-! # Data for grouping signed returns

The two clocks can have either sign before grouping. Only the block
has a positive lower bound and estimates in elapsed time. This
allows both a Young structure and a rectangle to use the same
construction.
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

/-- Data before grouping. The extension and
its limit are specified for the original symbols. -/
structure BlockData (ψ : BorelFlow M) (X Y ι : Type*) [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace ι] where
  phase_borel : BorelSpace M
  separable : TopologicalSpace.SeparableSpace M
  future : BorelCoordinate X
  past : BorelCoordinate Y
  countable : Countable ι
  symbols : MeasurableSingletonClass ι
  B : BranchData X Y ι
  b : X × Y → M
  u : X × Y → M
  stable_origin : Measurable b
  unstable_origin : Measurable u
  shift : Measurable (uncurry B.shift)
  bounded : ∃ K : ℝ, ∀ x y, |B.shift x y| ≤ K
  origin : ∀ x y, b (x,y) = ψ.act (B.shift x y) (u (x,y))
  A : ι → Set X
  F : X → X
  timeS : Measurable B.timeS
  timeU : ∀ i, Measurable (B.timeU i)
  stable : ∀ i, Measurable (B.stable i)
  returnS : ∀ i x, x ∈ A i → ∀ y, ψ.act (B.timeS x) (b (x,y)) = b (F x,B.stable i y)
  returnU : ∀ i x, x ∈ A i → ∀ y, ψ.act (B.timeU i y) (u (x,y)) = u (F x,B.stable i y)
  clock : ∀ i x, x ∈ A i → ∀ y,
    B.timeS x = B.timeU i y + B.shift (F x) (B.stable i y) - B.shift x y
  lam : ℝ
  ζ : ℝ
  C : ℝ
  exponent : ζ ≤ 1
  contract : ∀ i y v, dist (B.stable i y) (B.stable i v) ≤ lam * dist y v
  regular : ∀ x x' y, |B.shift x y - B.shift x' y| ≤ C * dist x x' ^ ζ
  ν : Measure X
  mass : ν univ = 1
  support : ν.IsOpenPosMeasure
  q : ι → X → ℝ
  strips : StripLaw B q F A ν
  distortion : Past.Distortion B q lam ζ C
  integrable : Integrable B.timeS ν
  start : Y
  E : NaturalExtension B q F A ν ζ
  coding : ∀ᵐ a ∂E.m.snd, ∃ z, Tendsto (fun n => B.prefix (pastWord a n) start) atTop (𝓝 z)

namespace BlockData
variable (D : BlockData ψ X Y ι)

/-- Estimates after grouping. The contraction
rate used in the orbit estimates may be larger than the product
of the branch contraction rates. -/
structure Bounds (k : ℕ) where
  c : ℝ
  positive : 0 < c
  lower : ∀ x ∈ ⋃ w, blockStrip D.F D.A k w, c ≤ elapsed D.F D.B.timeS k x
  lowerU : ∀ w : Fin k → ι, ∀ y, c ≤ D.B.wordTime (List.ofFn w) y
  rate : ℝ
  dominates : D.lam ^ k ≤ rate
  strict : rate < 1
  L : ℝ
  constant : 1 ≤ L
  regular : D.C ≤ L
  distortion : distortionBound D.lam D.ζ D.C ≤ L
  estimates : TimeEstimates ψ D.b D.u
    ⟨D.F^[k],elapsed D.F D.B.timeS k,⋃ w, blockStrip D.F D.A k w,c,positive,lower⟩ rate D.ζ L

end BlockData
end Flows.Framework
