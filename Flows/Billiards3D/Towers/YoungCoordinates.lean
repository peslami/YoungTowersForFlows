import Flows.Billiards3D.Towers.YoungObservations
import Flows.Billiards3D.Towers.JoinUniformTimes

/-! # Borel coordinates and uniform contraction on the supported product -/

open Billiard3D MeasureTheory Set Real Flows.Framework
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {hT : T.FiniteHorizon} {A : Block (periodic hT)}
    [MetricSpace A.I] {γ K δ : ℝ} {k : ℕ} {ι : Type}

namespace Support

/-- Full support for the restricted marginal. -/
theorem open_pos {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) : (core μ).IsOpenPosMeasure := by
  constructor
  rintro W hW ⟨x,hx⟩
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hW x hx
  exact ((positive μ x r hr).trans_le (measure_mono hs)).ne'

/-- Compact Borel coordinate. -/
theorem coordinate {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] (h : ∀ x y : X, dist x y ≤ 1) : BorelCoordinate X := by
  refine ⟨inferInstance,inferInstance,?_,h⟩
  let _ : MeasurableSpace (UniformSpace.Completion X) := borel _
  let _ : BorelSpace (UniformSpace.Completion X) := ⟨rfl⟩
  exact (isCompact_range (UniformSpace.Completion.continuous_coe X)).measurableSet

end Support

namespace Coded
variable {z : Orbit T} {β C lam : ℝ} {n₀ N : ℕ}
    (p : Coded (periodic hT) z β n₀ N C lam)

/-- Both symbolic coordinates. The support is a
closed subset of the compact future space. -/
theorem coordinates (hγ : 0 < γ) :
    letI := p.futureMetric hγ
    letI := p.pastMetric hγ
    BorelCoordinate p.block.first.support ∧ BorelCoordinate p.block.J := by
  let := p.futureMetric hγ
  let := p.pastMetric hγ
  have := p.future_borel hγ
  have := p.past_borel hγ
  have := p.future_compact hγ
  have := p.past_compact hγ
  have : CompactSpace p.block.first.support :=
    isCompact_iff_compactSpace.mp Measure.isClosed_support.isCompact
  refine ⟨Support.coordinate (fun x y => p.unit_diameter hγ x.val y.val),Support.coordinate ?_⟩
  intro y y'
  change Word.gap γ (p.past y) (p.past y') ≤ 1
  unfold Word.gap
  split
  · exact zero_le_one
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le)
    (Nat.cast_nonneg _))

end Coded
namespace Branches
variable [MetricSpace A.J] {R : Steps (periodic hT)} (P : Branches A R ι γ k)

/-- Contraction on every supported branch. -/
theorem contract (hγ : 0 < γ) :
    (∀ i x x', dist (P.inv i x) (P.inv i x') ≤ exp (-γ)*dist x x') ∧
    (∀ i y y', dist (P.e i y) (P.e i y') ≤ exp (-γ)*dist y y') := by
  have h (i) : exp (-γ*P.n i) ≤ exp (-γ) := by
    simpa using Word.exp_mono hγ (P.positive i)
  exact ⟨fun i x x' => (P.future i x x').trans (mul_le_mul_of_nonneg_right (h i) dist_nonneg),
    fun i y y' => (P.past i y y').trans (mul_le_mul_of_nonneg_right (h i) dist_nonneg)⟩

end Branches
end Flows.Billiards3D.Section
