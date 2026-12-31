module

public import Flows.Framework.Criteria.Symbolic
public import ErgodicTheory.Suspension.PartialReturn
public import ErgodicTheory.NaturalExtension.NaturalExtension
public import Mathlib.Topology.MetricSpace.Completion

/-! # Young structures for flows

The departure domain is the union of the strips. The two clocks are
related by an equality of real times, including on periodic orbits.
The regularity estimates are averaged over one unit of elapsed time.
-/

@[expose] public section
open MeasureTheory Set Filter Topology Function
open scoped ENNReal
namespace Flows.Framework
open Tower
variable {ι X Y M : Type*}

/-- Borel metric coordinate. Use the canonical
isometric copy inside the metric completion. The coordinate space
itself need not be complete. -/
def BorelCoordinate (X : Type*) [MetricSpace X] [MeasurableSpace X] : Prop :=
  BorelSpace X ∧ TopologicalSpace.SeparableSpace X ∧
    @MeasurableSet _ (borel (UniformSpace.Completion X))
      (range (fun x : X => (x : UniformSpace.Completion X))) ∧
    ∀ x y : X, dist x y ≤ 1

/-- Unit Lipschitz test. The sum of the two
bounds controls the supremum norm plus the Lipschitz constant. -/
def UnitLip [MetricSpace M] (g : M → ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 ∧ (∀ p, |g p| ≤ a) ∧
    ∀ p q, |g p - g q| ≤ b * dist p q

variable [MeasurableSpace M]

/-- Squared difference along two orbit segments.
The starting times can differ. The same elapsed time is integrated
in both terms against Lebesgue measure. -/
noncomputable def orbitDifference (ψ : BorelFlow M) (g : M → ℝ)
    (p q : M) (a b : ℝ) : ℝ :=
  ∫ s in Ico (0 : ℝ) 1, |g (ψ.act (s+a) p) - g (ψ.act (s+b) q)| ^ 2

variable [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι]

/-- Plaque estimates in elapsed time. In the
stable estimate the future is fixed, in the unstable estimate the
past is fixed. The last estimate concerns every point on an origin
orbit. -/
structure TimeEstimates (ψ : BorelFlow M) (b u : X × Y → M)
    (D : PartialReturn X) (lam ζ C : ℝ) : Prop where
  stable : ∀ g, UnitLip g → ∀ x y v t, 0 ≤ t →
    orbitDifference ψ g (b (x,y)) (b (x,v)) t t ≤ C * lam ^ D.count x t
  unstable : ∀ g, UnitLip g → ∀ x x' y t, 1 ≤ t →
    orbitDifference ψ g (u (x,y)) (u (x',y)) (-t) (-t) ≤ C * dist x x' ^ ζ
  shift : ∀ g, UnitLip g → ∀ x y s a, |a| ≤ (1 : ℝ) →
    orbitDifference ψ g (ψ.act s (u (x,y))) (ψ.act s (u (x,y))) a 0 ≤ C * |a| ^ ζ

/-- Definition 2.1 (Young structure). The strip law includes the
Borel inverse branches, strip bijections, coverage up to null sets,
invariance and Gibbs integral identities. The coding condition uses
the symbolic marginal before projection to the stable coordinate.
The stable and unstable origins have the same orbits by the origin
identity. -/
structure YoungStructure (ψ : BorelFlow M) (X Y ι : Type*)
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] where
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
  c : ℝ
  positive : 0 < c
  lower : ∀ x ∈ ⋃ i, A i, c ≤ B.timeS x
  lowerU : ∀ i y, c ≤ B.timeU i y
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
  constant : 1 ≤ C
  contract : ∀ i y v, dist (B.stable i y) (B.stable i v) ≤ lam * dist y v
  regular : ∀ x x' y, |B.shift x y - B.shift x' y| ≤ C * dist x x' ^ ζ
  estimates : TimeEstimates ψ b u ⟨F,B.timeS,⋃ i, A i,c,positive,lower⟩ lam ζ C
  ν : Measure X
  mass : ν univ = 1
  support : ν.IsOpenPosMeasure
  q : ι → X → ℝ
  strips : StripLaw B q F A ν
  distortion : Past.Distortion B q lam ζ C
  integrable : Integrable B.timeS ν
  start : Y
  coding : ∀ E : NaturalExtension B q F A ν ζ, ∀ᵐ a ∂E.m.snd,
    ∃ z, Tendsto (fun n => B.prefix (pastWord a n) start) atTop (𝓝 z)

/-- For Definition 2.1. Exponential tail. Only the stable return
time enters the exponential integral. -/
def YoungStructure.ExponentialTail {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Integrable (fun x => Real.exp (c * T.B.timeS x)) T.ν

end Flows.Framework
