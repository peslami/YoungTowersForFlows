module

public import Flows.Anosov.Sections.SectionArcDistance

/-! # Differentiation of the unstable label -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.UnstableSegment
open Adapted
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ : ℝ → M} {a b x y C : ℝ} {U : Chart M}

/-- Derivative of the unstable label. -/
theorem label_deriv (h : A.UnstableSegment γ a b) (hb : A.Adapted U)
    (hx : x ∈ Icc a b) (hp : γ x ∈ U.source) :
    HasDerivAt (fun z => (U (γ z)).1.1)
      (chartVector U (γ x) (mfderiv I₁ I₃ γ x 1)).1.1 x := by
  have hg := (h.smooth x hx).mdifferentiableAt one_ne_zero
  have hd := mdifferentiableAt_iff_differentiableAt.mp ((hb.forward hp).comp x hg)
  have he := mfderiv_comp_apply x (hb.forward hp) hg 1
  rw [mfderiv_eq_fderiv] at he
  change fderiv ℝ (U ∘ γ) x 1 = chartVector U (γ x) (mfderiv I₁ I₃ γ x 1) at he
  have hh := hd.hasFDerivAt.hasDerivAt
  rw [he] at hh
  exact hh.fst.fst

/-- A horizontal label bounds the length increment.
The mean value identity cancels the speed at a single interior point.
The two possible orientations are covered by the same inequality. -/
theorem horizontal_bound (h : A.UnstableSegment γ a b) (hb : A.Adapted U)
    (hs : MapsTo γ (Icc a b) U.source)
    (hc : ∀ z ∈ Icc a b, Relative.Compares A U C (γ z))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hlt : x < y) :
    A.arcCoord γ a y - A.arcCoord γ a x ≤ C * |(U (γ y)).1.1 - (U (γ x)).1.1| := by
  have hi : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have ho : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
  have hd := fun z (hz : z ∈ Icc x y) => h.label_deriv hb (hi hz) (hs (hi hz))
  obtain ⟨z,hz,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    _ (A.arcSpeed γ) hlt (h.coord_continuous.mono hi) (fun _ hw => h.coord_deriv (ho hw))
    (fun w => (U (γ w)).1.1) (fun w => (chartVector U (γ w) (mfderiv I₁ I₃ γ w 1)).1.1)
    (fun w hw => (hd w hw).continuousAt.continuousWithinAt) (fun w hw => hd w (Ioo_subset_Icc_self hw))
  have hz' := hi (Ioo_subset_Icc_self hz)
  have hp := h.positive _ hz'
  have hq := sub_pos.mpr (h.coord_strict hx hy hlt)
  have hv : A.arcSpeed γ z ≤ C * |(chartVector U (γ z) (mfderiv I₁ I₃ γ z 1)).1.1| :=
    (hc z hz' _ (h.tangent _ hz')).1
  have he' := congrArg abs he
  rw [abs_mul,abs_of_pos hp,abs_mul,abs_of_pos hq] at he'
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,he',mul_left_comm]
  exact mul_le_mul_of_nonneg_left hv hq.le

end Flows.Anosov.Flow.UnstableSegment
