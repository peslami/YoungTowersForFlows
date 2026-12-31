module

public import Flows.Anosov.Passages.PassagePair

/-! # Uniform oscillation on passage rectangles -/

@[expose] public section
open Set
noncomputable section
namespace Flows.Anosov.Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {p q : M} {T U D s t : ℝ}

/-- Combination of shifts.
Add the changes of time required to reach the boxes. -/
theorem Linked.translate (h : Linked A T U (A.act s p) (A.act t q))
    (hs : |s| ≤ D) (ht : |t| ≤ D) : Linked A T (U+D) p q := by
  obtain ⟨b,u,v,h,r,l,hb,hl,hr,hl',hp⟩ := h
  refine ⟨b,u,v,h,r+s,l+t,hb,hl,(abs_add_le _ _).trans (add_le_add hr hs),
    (abs_add_le _ _).trans (add_le_add hl' ht),?_⟩
  rw [← A.add r s,← A.add l t]
  exact hp

/-- Rectangle through two boxes.
Specify the endpoint labels and bounded shifts at the two times. -/
structure Rectangle (A : Flow M) (T D : ℝ) where
  I : Set ℝ
  J : Set ℝ
  first : Box A
  last : Box A
  point : ℝ → ℝ → M
  start : ℝ → ℝ → ℝ
  finish : ℝ → ℝ → ℝ
  times : ∀ x ∈ I, ∀ y ∈ J, |start x y| ≤ D ∧ |finish x y| ≤ D
  initial : ∀ x ∈ I, ∀ y ∈ J, A.act (start x y) (point x y) ∈ first.outerBox
  final : ∀ x ∈ I, ∀ y ∈ J, A.act T (A.act (finish x y) (point x y)) ∈ last.outerBox
  stable : ∀ x ∈ I, ∀ y ∈ J, ∀ v ∈ J,
    (first.b (A.act (start x v) (point x v))).1.1 =
    (first.b (A.act (start x y) (point x y))).1.1
  unstable : ∀ x ∈ I, ∀ u ∈ I, ∀ y ∈ J,
    (last.b (A.act T (A.act (finish u y) (point u y)))).1.2 =
    (last.b (A.act T (A.act (finish x y) (point x y)))).1.2

/-- Uniform oscillation of orbit integrals.
Join two points through an intermediate corner using one link of each kind. -/
theorem integral_oscillation (A : Flow M) {f : M → ℝ} {η H : ℝ}
    (hf : Flows.Framework.HolderControl f η H) (he : 0 < η) (D : ℝ) :
    ∃ B : ℝ, ∀ T : ℝ, 0 ≤ T → ∀ R : Rectangle A T D,
      ∀ x ∈ R.I, ∀ y ∈ R.J, ∀ u ∈ R.I, ∀ v ∈ R.J,
      |(∫ t in (0:ℝ)..T, f (A.act t (R.point x y))) -
        (∫ t in (0:ℝ)..T, f (A.act t (R.point u v)))| ≤ B := by
  obtain ⟨B,h⟩ := rectangle A hf he (3+D)
  refine ⟨B,?_⟩
  intro T ht R x hx y hy u hu v hv
  apply h T ht
  refine ⟨R.point x v,?_,?_⟩
  · exact (R.first.stable (R.initial x hx y hy) (R.initial x hx v hv)
      (R.stable x hx y hy v hv)).translate (R.times x hx y hy).1 (R.times x hx v hv).1
  exact (R.last.unstable (R.final x hx v hv) (R.final u hu v hv)
    (R.unstable x hx u hu v hv)).translate (R.times x hx v hv).2 (R.times u hu v hv).2

end Flows.Anosov.Passage
