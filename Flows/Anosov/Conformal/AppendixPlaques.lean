module

public import Flows.Anosov.Conformal.AppendixComparison

/-! # Uniform plaque masses from two discrete covering bounds -/

@[expose] public section
open Set Filter MeasureTheory Real Function Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {φ : M → ℝ} {α K a R P r σ t : ℝ}

namespace LeafDistance
variable {D E : LeafDistance A ℝ a} {L δ τ J : ℝ} {V : ℝ → Set ℝ} {d' : M → M → ℝ}
    {C : Set (LeafDistance A ℝ a)} {c B : ℝ≥0∞}

/-- Discrete plaque bounds. Use only the two indicated
radii of the auxiliary metric. In arclength coordinates each leaf is ℝ. -/
def DiscreteBounds (D : LeafDistance A ℝ a) (V : ℝ → Set ℝ) (d' : M → M → ℝ)
    (φ : M → ℝ) (P r L J : ℝ) (c B : ℝ≥0∞) : Prop :=
  ∀ p, c ≤ (D.discrete V d' φ P (J*(2*r)) p).value (V p) ∧
    (D.discrete V d' φ P (r/(4*L)/J) p).value (V p) ≤ B

/-- Translated family. For every signed time the image
leaf has an arclength parametrization in the same family. -/
def Translated (C : Set (LeafDistance A ℝ a)) : Prop :=
  ∀ D ∈ C, ∀ t : ℝ, ∃ E ∈ C, ∃ e : ℝ ≃ₜ ℝ,
    (∀ p, E.point (e p) = A.act t (D.point p)) ∧
    (∀ b p q, E.d b (e p) (e q) = D.d (b+t) p q)

/-- Uniform bounds at two radii. A positive lower
bound at the larger radius and a finite upper bound at the smaller radius
hold independently of the leaf and the center. -/
def MassBounds (C : Set (LeafDistance A ℝ a)) (ha : 0 < a) (φ : M → ℝ)
    (P r δ τ : ℝ) (c B : ℝ≥0∞) : Prop :=
  0 < c ∧ B ≠ ⊤ ∧ ∀ D ∈ C, ∀ p, c ≤ D.leafMeasure ha φ P r (Metric.ball p δ) ∧
    D.leafMeasure ha φ P r (Metric.ball p τ) ≤ B

/-- From plaques to balls. Compare with the continuous
covering measure only on the two Borel balls. No measurability of the
intermediate plaques is needed. -/
theorem mass_bounds (hφ : HolderControl φ α K) (hα : 0 < α) (ha : 0 < a)
    (hd : ComparableMetric d' J) (hl : 0 < L) (hr : 0 < r) (hs : r < δ) (hτ : 0 < τ)
    (hc : 0 < c) (hb : B ≠ ⊤)
    (h : ∀ D ∈ C, ∃ V, D.Plaques V τ δ L ∧ D.DiscreteBounds V d' φ P r L J c B) :
    ∃ c', MassBounds C ha φ P r δ τ c' B := by
  let F := ENNReal.ofReal (exp (K + |P| + K / (a*α) * r^α))
  have hf : F ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  have hf' : F ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨F⁻¹ * c,ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hf') hc.ne',hb,?_⟩
  intro D hD p
  obtain ⟨V,hV,hv⟩ := h D hD
  rw [D.measure_eq ha Metric.isOpen_ball.measurableSet,
    D.measure_eq ha Metric.isOpen_ball.measurableSet]
  have hm : Monotone (D.family φ P r).value :=
    fun _ _ hh => (D.family φ P r).outer.mono hh
  constructor
  · have hu := (hv p).1.trans (hV.lower ha hd hτ hφ hα P r p)
    refine le_trans (mul_le_mul_right hu F⁻¹) ?_
    change F⁻¹ * (F * _) ≤ _
    rw [← mul_assoc, ENNReal.inv_mul_cancel hf hf', one_mul]
    apply hm
    intro q hq
    rw [Metric.mem_ball,dist_comm]
    exact hV.outer p q hq
  · refine le_trans (hm ?_) ((hV.upper hl hd hr hs (hφ.continuous hα) P p).trans (hv p).2)
    intro q hq
    exact hV.inner p q (by rw [dist_comm]; exact hq)

/-- Uniform cost bound for translations. The image mass
is at most a factor depending only on elapsed time, the potential bound
and the absolute pressure times the source mass. -/
theorem translate_upper (hφ : HolderControl φ α K) (hα : 0 < α) (ha : 0 < a)
    (hr : 0 < r) (P t : ℝ) (e : ℝ ≃ₜ ℝ)
    (hp : ∀ p, E.point (e p) = A.act t (D.point p))
    (hd : ∀ b p q, E.d b (e p) (e q) = D.d (b+t) p q)
    {Z : Set ℝ} (hz : MeasurableSet Z) :
    E.leafMeasure ha φ P r (e '' Z) ≤
      ENNReal.ofReal (exp ((K+|P|)*|t|)) * D.leafMeasure ha φ P r Z := by
  rw [translate_measure hφ hα ha hr P t e hp hd hz, ← setLIntegral_const]
  refine lintegral_mono fun p => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
  have ht := (abs_le.mp (A.logCost_change hφ hα (D.point p) P t 0)).1
  simp [logCost,show Visits.total A φ 0 (D.point p) = 0 by simp [Visits.total]] at ht
  linarith only [ht]

end LeafDistance
end Flows.Anosov.Flow
