module

public import Flows.Anosov.Conformal.AppendixDistortion
public import Flows.Anosov.Conformal.AppendixDensity

/-! # Leaf distances, terminal balls and their Borel measures -/

@[expose] public section
open Set Filter MeasureTheory Real Function Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {φ : M → ℝ} {α K a R P r σ t : ℝ}

/-- Intrinsic distance at elapsed time. The space X is
a strong unstable leaf with its own metric. Its image under the flow has
distance d t, pulled back to the initial leaf. -/
structure LeafDistance (A : Flow M) (X : Type) [MetricSpace X] (a : ℝ) where
  point : X → M
  d : ℝ → X → X → ℝ
  initial : ∀ x y, d 0 x y = dist x y
  ambient : ∀ t x y, dist (A.act t (point x)) (A.act t (point y)) ≤ d t x y
  contract : ∀ s t : ℝ, s ≤ t → ∀ x y, d s x y ≤ exp (-a*(t-s)) * d t x y

namespace LeafDistance
variable (D : LeafDistance A X a)

/-- Continuity of inclusion. Intrinsic distance dominates
ambient distance at time zero. -/
theorem continuous : Continuous D.point := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  simpa [D.initial, A.zero] using D.ambient 0 x y

/-- Continuous covering family. A center and a real
duration specify a terminal ball with logarithmic cost Iₜ−tP. -/
def family (φ : M → ℝ) (P r : ℝ) : TimedCover X (X × ℝ) where
  ball i := {q | D.d i.2 i.1 q < r}
  time i := i.2
  logCost i := A.logCost φ P i.2 (D.point i.1)

/-- Initial radius. Pull the terminal radius back by the
entire duration. -/
theorem radius {x y : X} (ht : 0 ≤ t) (h : D.d t x y < r) :
    dist x y < exp (-a*t) * r := by
  have he := D.contract 0 t ht x y
  rw [D.initial, sub_zero] at he
  exact he.trans_lt (mul_lt_mul_of_pos_left h (exp_pos _))

/-- Shrinking balls. The contraction estimate is uniform
in the center. -/
theorem shrinking (ha : 0 < a) (φ : M → ℝ) (P r : ℝ) : (D.family φ P r).Shrinks := by
  intro ε hε
  have he : Tendsto (fun t : ℝ => exp (-a*t) * r) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))).mul_const r
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and
    (he.eventually (gt_mem_nhds (half_pos hε))))
  refine ⟨T,?_⟩
  rintro ⟨p,t⟩ ht x hx y hy
  obtain ⟨h0,hb⟩ := hT t ht
  have hx' := (D.radius h0 (show D.d t p x < r from hx)).trans hb
  have hy' := (D.radius h0 (show D.d t p y < r from hy)).trans hb
  linarith [dist_triangle x p y, dist_comm x p]

/-- Distortion in a terminal ball. The terminal radius
controls the logarithmic cost, independently of duration and center. -/
theorem cost_distortion (hφ : HolderControl φ α K) (hα : 0 < α) (ha : 0 < a)
    {x y : X} (ht : 0 ≤ t) (h : D.d t x y ≤ r) :
    |A.logCost φ P t (D.point x) - A.logCost φ P t (D.point y)| ≤ K / (a*α) * r^α := by
  have hr := dist_nonneg.trans ((D.ambient t x y).trans h)
  rw [logCost,logCost,sub_sub_sub_cancel_right]
  apply A.terminal_distortion _ hφ hα ha hr ht
  intro b hb
  rw [add_zero, backward_act, A.add, A.add, dist_comm, mul_comm]
  refine (D.ambient _ x y).trans ((D.contract _ t (by linarith) x y).trans ?_)
  rw [show t-(-b+t) = b by ring]
  exact mul_le_mul_of_nonneg_left h (exp_pos _).le

variable [MeasurableSpace X] [BorelSpace X]

/-- Strong leaf measure. Use the Borel sets of the
intrinsic metric. -/
def leafMeasure (ha : 0 < a) (φ : M → ℝ) (P r : ℝ) : Measure X :=
  (D.family φ P r).measure (D.shrinking ha φ P r)

/-- Leaf covering formula. Every Borel set has precisely
the cost obtained from long terminal balls. -/
theorem measure_eq (ha : 0 < a) {Z : Set X} (hz : MeasurableSet Z) :
    D.leafMeasure ha φ P r Z = (D.family φ P r).value Z :=
  TimedCover.measure_apply _ hz

end LeafDistance
end Flows.Anosov.Flow
