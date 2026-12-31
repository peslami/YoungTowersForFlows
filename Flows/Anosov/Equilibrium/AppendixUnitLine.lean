module

public import Flows.Anosov.Equilibrium.AppendixGeometricArc
public import Flows.Anosov.Sections.SectionArcCoord

/-! # Translation on a complete unstable line parametrized by length -/

@[expose] public section
open Set Filter Real Metric MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a : ℝ} {D : LeafDistance A ℝ a}

/-- Complete unit speed unstable curve.
The distances at each time are intrinsic distances in the transported arclength. -/
structure UnitLine (D : LeafDistance A ℝ a) : Prop where
  regular : ∀ x y, x < y → A.UnstableSegment D.point x y
  speed : ∀ x, A.arcSpeed D.point x = 1
  length : ∀ t x y, D.d t x y = dist (A.arcCoord (A.act t ∘ D.point) 0 x)
    (A.arcCoord (A.act t ∘ D.point) 0 y)

/-- Derivative of the transported arclength.
The multiplier acts on the speed in the original parameter. -/
theorem UnitLine.deriv_at (h : D.UnitLine) (t x : ℝ) :
    HasDerivAt (A.arcCoord (A.act t ∘ D.point) 0) (A.un t (D.point x)) x := by
  have hs := h.regular (min x 0 - 1) (max x 0 + 1)
    (by linarith [min_le_left x (0:ℝ),le_max_left x (0:ℝ)])
  have hx : x ∈ Ioo (min x 0 - 1) (max x 0 + 1) :=
    ⟨by linarith [min_le_left x (0:ℝ)],by linarith [le_max_left x (0:ℝ)]⟩
  have hc := (hs.transport t).speed_continuous
  have ht := hc.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hi : IntervalIntegrable (A.arcSpeed (A.act t ∘ D.point)) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_comm]
    exact hc.mono (Icc_subset_Icc (by simp) (by simp))
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx) ht
  rw [hs.speed_act t (Ioo_subset_Icc_self hx),h.speed,mul_one] at hd
  exact hd

/-- Full range.
The contraction estimate in negative time bounds the image of each symmetric interval
from below in positive time. -/
theorem UnitLine.onto (h : D.UnitLine) (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t)
    (hs : StrictMono (A.arcCoord (A.act t ∘ D.point) 0)) :
    Function.Surjective (A.arcCoord (A.act t ∘ D.point) 0) := by
  let f := A.arcCoord (A.act t ∘ D.point) 0
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (h.deriv_at t x).continuousAt
  have hd (x y : ℝ) (hxy : x ≤ y) : y-x ≤ f y-f x := by
    have h₀ := D.contract 0 t ht y x
    rw [D.initial,h.length] at h₀
    have hh := h₀.trans (mul_le_of_le_one_left dist_nonneg
      (Real.exp_le_one_iff.mpr (by rw [sub_zero]; nlinarith)))
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy),Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (hs.monotone hxy))] at hh
    exact hh
  have hz : f 0 = 0 := by simp [f,arcCoord]
  intro y
  have hy : -|y| ≤ |y| := neg_le_self (abs_nonneg y)
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc hy hc.continuousOn
    (show y ∈ Icc (f (-|y|)) (f |y|) from
      ⟨by linarith [hd (-|y|) 0 (neg_nonpos.mpr (abs_nonneg y)),neg_abs_le y],
       by linarith [hd 0 |y| (abs_nonneg y),le_abs_self y]⟩)
  exact ⟨x,hx⟩

/-- Translation is differentiable.
Use signed arclength for the new orientation on the entire image line. -/
theorem UnitLine.arc (h : D.UnitLine) (ha : 0 < a) : D.ArcTranslation := by
  intro t ht
  let f := A.arcCoord (A.act t ∘ D.point) 0
  have hd (x : ℝ) : deriv f x = A.un t (D.point x) := (h.deriv_at t x).deriv
  have hs : StrictMono f := strictMono_of_deriv_pos fun x => by
    rw [hd]
    exact A.factor_pos A.unstable_line _ _
  let e := (StrictMono.orderIsoOfSurjective f hs (h.onto ha ht hs)).toHomeomorph
  refine ⟨e,h.length t,fun x => (h.deriv_at t x).differentiableAt,?_⟩
  intro x
  change |deriv f x| = _
  rw [hd]
  exact abs_of_pos (A.factor_pos A.unstable_line _ _)

end Flows.Anosov.Flow.LeafDistance
