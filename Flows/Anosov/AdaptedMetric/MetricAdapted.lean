module

public import Flows.Anosov.AdaptedMetric.MetricWitness
public import Flows.Anosov.AdaptedMetric.MetricDistance

/-! # The smooth adapted metric -/

@[expose] public section
open Manifold Bundle Set Real
open scoped ContDiff
noncomputable section
namespace Flows.Anosov.Flow
open Equilibrium
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
local notation "TM" => (fun x : M => TangentSpace I₃ x)

/-- Adapted Riemannian metric.
Measure both invariant lines in the same smooth metric with the same exponent. -/
structure AdaptedMetric where
  g : RiemannianBundle TM
  regular : letI := A.smooth
            letI := g
            IsContMDiffRiemannianBundle I₃ ∞ Space TM
  a : ℝ
  pos : 0 < a
  contracts : ∀ t : ℝ, 0 ≤ t → ∀ x,
    (∀ v ∈ A.stable x, lengthIn g (A.act t x) (A.push t x v) ≤ exp (-a*t) * lengthIn g x v) ∧
    (∀ v ∈ A.unstable x, lengthIn g (A.act (-t) x) (A.push (-t) x v) ≤ exp (-a*t) * lengthIn g x v)

/-- Lemma A.1 (Adapted metric).
Use the logarithm of the common contraction base for the exponential rate. -/
theorem adapted_metric : Nonempty A.AdaptedMetric := by
  obtain ⟨g,hg,b,hb,h⟩ := Smoothing.flow_metric A
  refine ⟨g,hg,-log b,neg_pos.mpr (log_neg hb.1 hb.2),fun t ht x => ?_⟩
  rw [neg_neg,← Real.rpow_def_of_pos hb.1]
  exact h t ht x

namespace AdaptedMetric
variable {A} (G : A.AdaptedMetric)

/-- Continuity of the new metric. -/
theorem continuous :
    letI := A.smooth
    letI := G.g
    IsContinuousRiemannianBundle Space TM := by
  let := A.smooth
  let := G.g
  obtain ⟨g,hg,he⟩ := G.regular.exists_contMDiff
  exact ⟨g,hg.continuous,he⟩

/-- Length distance in the adapted metric.
Comparison with the original metric gives a finite distance. -/
@[instance_reducible] def space : MetricSpace M :=
  letI := A.smooth
  let h := (comparable A G.g G.continuous).choose_spec.2
  letI := G.g
  letI := G.continuous
  letI := EMetricSpace.ofRiemannianMetric I₃ M
  EMetricSpace.toMetricSpace fun x y =>
    (h x y).1

/-- The two distances are bi-Lipschitz equivalent. -/
theorem comparable_dist :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : M,
      @dist M G.space.toDist x y ≤ C * dist x y ∧
      dist x y ≤ C * @dist M G.space.toDist x y := by
  obtain ⟨C,hC,h⟩ := comparable A G.g G.continuous
  exact ⟨C,hC,fun x y => (h x y).2⟩

/-- The same flow with the adapted metric.
The action, tangent splitting and generator are unchanged. -/
def model : @Flow M G.space inferInstance :=
  @Flow.mk M G.space _ A.compact A.connected A.smooth G.g G.regular
    (@IsRiemannianManifold.mk _ _ _ _ _ I₃ M _ G.space.toPseudoEMetricSpace _ G.g
      (fun _ _ => rfl)) A.act A.zero A.add A.joint A.spatial A.X A.generator A.trajectories
    A.nonzero A.stable A.unstable A.stable_line A.unstable_line A.splitting A.invariant
    ⟨1,G.a,one_pos,G.pos,fun t ht x => by rw [one_mul]; exact G.contracts t ht x⟩

/-- For Lemma A.1. The two backward multipliers.
Both orientations have leading constant one in the adapted geometry. -/
theorem multipliers (t : ℝ) (ht : 0 ≤ t) (x : M) :
    @Flow.un M G.space _ G.model (-t) x ≤ exp (-G.a*t) ∧
    @Flow.un M G.space _ (@Flow.backward M G.space _ G.model) (-t) x ≤ exp (-G.a*t) := by
  constructor
  · exact @Flow.factor_upper M G.space _ G.model _ A.unstable_line (-t) x _
      (G.contracts t ht x).2
  · refine @Flow.factor_upper M G.space _ (@Flow.backward M G.space _ G.model) _
      A.stable_line (-t) x _ ?_
    change ∀ v ∈ A.stable x, lengthIn G.g (A.act (- -t) x) (A.push (- -t) x v) ≤
      exp (-G.a*t) * lengthIn G.g x v
    rw [neg_neg]
    exact (G.contracts t ht x).1

end AdaptedMetric
end Flows.Anosov.Flow
