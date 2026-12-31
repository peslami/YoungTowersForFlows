module

public import Flows.Anosov.Equilibrium.AppendixArcRestriction

/-! # Paired label changes on an overlap -/

@[expose] public section
open Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U V : Passage.Box A}



/-- Label change on one side.
Both the target label and the orbit shift depend only on the source label. -/
structure LabelChange (U V : Passage.Box A) where
  I : Set ℝ
  f : ℝ → ℝ
  s : ℝ → ℝ
  compact : IsCompact I
  interval : OrdConnected I
  nonempty : I.Nonempty
  inside : I ⊆ labels U
  cont : ContinuousOn f I
  inj : InjOn f I
  into : MapsTo f I (labels V)
  shift : ContinuousOn s I

/-- Overlap in strong coordinates.
The second shift is measured in reverse time. The two identities fix both
strong origins without any convention about a shortest return. -/
structure BoxOverlap (U V : Passage.Box A) where
  X : LabelChange U V
  Y : LabelChange U V
  point : ∀ x ∈ X.I, ∀ y ∈ Y.I,
    A.act (-Y.s y) ((outer_origin U).oU x y) = (outer_origin V).oU (X.f x) (Y.f y)
  circuit : ∀ x ∈ X.I, ∀ y ∈ Y.I, X.s x =
    -(outer_origin U).D x y + -Y.s y - (-(outer_origin V).D (X.f x) (Y.f y))

/-- Uniform bound on both shifts. -/
theorem BoxOverlap.bounded (B : BoxOverlap U V) :
    ∃ L ≥ 4, (∀ x ∈ B.X.I, |B.X.s x| ≤ L) ∧ (∀ y ∈ B.Y.I, |B.Y.s y| ≤ L) := by
  obtain ⟨l,hl⟩ := B.X.compact.exists_bound_of_continuousOn B.X.shift
  obtain ⟨k,hk⟩ := B.Y.compact.exists_bound_of_continuousOn B.Y.shift
  refine ⟨max 4 (max l k),le_max_left _ _,fun x hx => ?_,fun y hy => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hl _ hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  rw [← Real.norm_eq_abs]
  exact (hk _ hy).trans ((le_max_right _ _).trans (le_max_right _ _))

namespace BoxOverlap

/-- Tracking the two center coordinates.
Use one common label on the opposite side to transfer each tracking estimate. -/
theorem tracks (B : BoxOverlap U V) {a : ℝ}
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ x, A.un (-t) x ≤ exp (-a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x, A.backward.un (-t) x ≤ exp (-a*t)) :
    let H := outer_origin U
    let G := outer_origin V
    ∃ R S : ℝ, 0 ≤ R ∧ 0 ≤ S ∧
      (∀ x ∈ B.X.I, A.Tracks (H.oU x 0) (G.oU (B.X.f x) 0) (B.X.s x) a R) ∧
      (∀ y ∈ B.Y.I, A.backward.Tracks (H.oU 0 y) (G.oU 0 (B.Y.f y)) (B.Y.s y) a S) := by
  intro H G
  obtain ⟨L,hL,_,hy⟩ := B.bounded
  obtain ⟨r,hr,h⟩ := adapted_tracking U hu hs
  obtain ⟨s,hs',g⟩ := adapted_tracking V hu hs
  obtain ⟨R,hR,k⟩ := overlap_tracking A a hr.le hs'.le L
  obtain ⟨S,hS,k'⟩ := overlap_tracking A.backward a hr.le hs'.le L
  refine ⟨R,S,hR,hS,?_,?_⟩
  · obtain ⟨y,hy'⟩ := B.Y.nonempty
    intro x hx
    rw [B.circuit x hx y hy']
    apply k _ _ _ _ _ _ _ (h _ (B.X.inside hx) _ (B.Y.inside hy')).1
      (g _ (B.X.into hx) _ (B.Y.into hy')).1 (B.point x hx y hy')
    · rw [abs_neg]
      exact (outer_times (B.X.into hx) (B.Y.into hy')).2.trans hL
    rw [abs_neg]; exact hy y hy'
  obtain ⟨x,hx⟩ := B.X.nonempty
  intro y hy'
  have he := k' _ _ _ _ _ _ (B.Y.s y) (h _ (B.X.inside hx) _ (B.Y.inside hy')).2
    (g _ (B.X.into hx) _ (B.Y.into hy')).2 (B.point x hx y hy') (by simpa using
      (show 0 ≤ L by linarith)) (hy y hy')
  simpa only [zero_add,sub_zero] using he

end BoxOverlap
end Flows.Anosov.Equilibrium
