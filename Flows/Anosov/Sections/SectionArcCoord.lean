module

public import Flows.Anosov.RelativeMotion.RelativeArcScale
public import Flows.Anosov.Geometry.Factors

/-! # Arclength on unstable arcs -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ : ℝ → M} {a b x y : ℝ}

/-- Speed and cumulative length on an unstable arc.
The parameter need not give unit speed. -/
def arcSpeed (A : Flow M) (γ : ℝ → M) (x : ℝ) :=
  A.len (γ x) (mfderiv I₁ I₃ γ x 1)

/-- Signed length from the initial parameter. -/
def arcCoord (A : Flow M) (γ : ℝ → M) (a x : ℝ) :=
  ∫ s in a..x, A.arcSpeed γ s

/-- Regular unstable segment.
Regularity at the endpoints permits restriction without changing the velocity. -/
structure UnstableSegment (A : Flow M) (γ : ℝ → M) (a b : ℝ) : Prop where
  lt : a < b
  smooth : ∀ x ∈ Icc a b, ContMDiffAt I₁ I₃ 1 γ x
  tangent : ∀ x ∈ Icc a b, mfderiv I₁ I₃ γ x 1 ∈ A.unstable (γ x)
  positive : ∀ x ∈ Icc a b, 0 < A.arcSpeed γ x

namespace UnstableSegment

/-- Continuity of the speed in the given metric. -/
theorem speed_continuous (h : A.UnstableSegment γ a b) :
    ContinuousOn (A.arcSpeed γ) (Icc a b) := by
  let := A.smooth
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply A.len_continuous
  have ht := (h.smooth x hx).continuousAt_tangentMap le_rfl
    (x₀ := (⟨x,1⟩ : TangentBundle I₁ ℝ))
  have he : Continuous (fun t : ℝ => (⟨t,1⟩ : TangentBundle I₁ ℝ)) :=
    (tangentBundleModelSpaceHomeomorph I₁).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  exact ht.comp (f := fun t : ℝ => (⟨t,1⟩ : TangentBundle I₁ ℝ)) he.continuousAt

/-- Continuity of the length coordinate. -/
theorem coord_continuous (h : A.UnstableSegment γ a b) :
    ContinuousOn (A.arcCoord γ a) (Icc a b) := by
  have hi : IntegrableOn (A.arcSpeed γ) (uIcc a b) := by
    rw [uIcc_of_le h.lt.le]
    exact h.speed_continuous.integrableOn_Icc
  have he := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le h.lt.le] at he
  exact he

/-- Derivative of the length coordinate. -/
theorem coord_deriv (h : A.UnstableSegment γ a b) (hx : x ∈ Ioo a b) :
    HasDerivAt (A.arcCoord γ a) (A.arcSpeed γ x) x := by
  have hi : IntervalIntegrable (A.arcSpeed γ) volume a x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.1.le]
    exact h.speed_continuous.mono (Icc_subset_Icc le_rfl hx.2.le)
  exact intervalIntegral.integral_hasDerivAt_right hi
    ((h.speed_continuous.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (h.speed_continuous.continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- Strict increase in the original parameter. -/
theorem coord_strict (h : A.UnstableSegment γ a b) :
    StrictMonoOn (A.arcCoord γ a) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) h.coord_continuous
  rw [interior_Icc]
  intro z hz
  rw [(h.coord_deriv hz).deriv]
  exact h.positive _ (Ioo_subset_Icc_self hz)

/-- The unstable multiplier acts on speed. -/
theorem speed_act (h : A.UnstableSegment γ a b) (t : ℝ) (hx : x ∈ Icc a b) :
    A.arcSpeed (A.act t ∘ γ) x =
      A.factor A.unstable A.unstable_line t (γ x) * A.arcSpeed γ x := by
  unfold arcSpeed
  rw [mfderiv_comp_apply x ((A.spatial t).mdifferentiable (by decide) (γ x))
    ((h.smooth _ hx).mdifferentiableAt one_ne_zero)]
  exact A.factor_spec A.unstable_line t _ _ (h.tangent x hx)

/-- Transport preserves regular unstable segments. -/
theorem transport (h : A.UnstableSegment γ a b) (t : ℝ) :
    A.UnstableSegment (A.act t ∘ γ) a b := by
  refine ⟨h.lt,fun z hz => ?_,fun z hz => ?_,fun z hz => ?_⟩
  · exact (((A.spatial t).of_le (by decide : (1:WithTop ℕ∞) ≤ 3)) (γ z)).comp z (h.smooth z hz)
  · rw [mfderiv_comp_apply z ((A.spatial t).mdifferentiable (by decide) (γ z))
      ((h.smooth _ hz).mdifferentiableAt one_ne_zero)]
    exact (A.invariant t _ _).2.mp (h.tangent z hz)
  rw [h.speed_act t hz]
  exact mul_pos (A.factor_pos A.unstable_line _ _) (h.positive z hz)

/-- Exact expansion of a subinterval.
Cauchy's mean value theorem uses the same original parameter for both
length coordinates. The point of evaluation lies strictly inside. -/
theorem coord_ratio (h : A.UnstableSegment γ a b) (t : ℝ)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hlt : x < y) :
    ∃ z ∈ Ioo x y, A.arcCoord (A.act t ∘ γ) a y - A.arcCoord (A.act t ∘ γ) a x =
      A.factor A.unstable A.unstable_line t (γ z) *
        (A.arcCoord γ a y - A.arcCoord γ a x) := by
  have hs : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have hi : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
  have g := h.transport t
  obtain ⟨z,hz,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    _ (A.arcSpeed γ) hlt (h.coord_continuous.mono hs) (fun _ hu => h.coord_deriv (hi hu))
    _ (A.arcSpeed (A.act t ∘ γ)) (g.coord_continuous.mono hs)
      (fun _ hu => g.coord_deriv (hi hu))
  have hz' := Ioo_subset_Icc_self (hi hz)
  rw [h.speed_act t hz',← mul_assoc,mul_comm _ (A.factor _ _ _ _)] at he
  exact ⟨z,hz,mul_right_cancel₀ (h.positive _ hz').ne' he⟩

end UnstableSegment
end Flows.Anosov.Flow
