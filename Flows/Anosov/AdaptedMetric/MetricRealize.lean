module

public import Flows.Anosov.AdaptedMetric.MetricLocalized

/-! # Realization of local energy and derivative pairs -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Smoothing
open Flows.Anosov.Equilibrium
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
local notation "TM" => (fun x : M => TangentSpace I₃ x)
local notation "T" => TangentBundle I₃ M

open Flows.Anosov.Flow Flow.Normal Charts
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
local notation "Iᵖ" => 𝓘(ℝ, Coordinates × Coordinates)
variable {b : Chart M}
open Flow.Plante.ClockAtlas
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] matrixNorm matrixSpace matrixDerivative
variable {η : M → ℝ} {F : Coordinates → LocalForm}

variable [IsManifold I₃ ∞ M]

/-- The local expression for a smooth matrix is continuous
on the full tangent bundle. -/
theorem field_continuous (hb : full b) (he : ContMDiff I₃ I₁ 1 η)
    (hs : tsupport η ⊆ b.source) (hf : ContDiff ℝ ∞ F) :
    Continuous (readField A b η F) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hp : ContinuousAt (fun p : T => p.1) z :=
    (FiberBundle.continuous_proj Space TM).continuousAt
  by_cases hz : z.1 ∈ tsupport η
  · have hc : ContinuousAt (fun p : T => b p.1) z := (b.continuousAt (hs hz)).comp
      (f := fun p : T => p.1) hp
    have hd : Continuous (data F) :=
      hf.continuous.prodMk (hf.continuous_fderiv (by simp))
    exact (pair_continuous A hb he hs).continuousAt.comp
      (f := fun w : T => (data F (b w.1),w))
      ((hd.continuousAt.comp hc).prodMk continuousAt_id)
  · apply (continuousAt_const (y := (0 : ℝ × ℝ))).congr
    filter_upwards [hp ((isClosed_tsupport η).isOpen_compl.mem_nhds hz)] with w hw
    exact (pair_zero A b he (z := w) hw _).symm

omit [IsManifold I₃ ∞ M] in
/-- Lemma 34a. The derivative formula extends by zero off the support. -/
theorem field_curve (hb : full b) (he : ContMDiff I₃ I₁ 1 η)
    (hs : tsupport η ⊆ b.source) (hf : ContDiffOn ℝ 1 F b.target) (z : T) :
    HasDerivAt (fun t => (readField A b η F (lift A z t)).1)
      (readField A b η F z).2 0 := by
  by_cases hz : z.1 ∈ tsupport η
  · exact field_derivative A hb.three he (hs hz) ((hf.contDiffAt
      (b.open_target.mem_nhds (b.map_source (hs hz)))).differentiableAt one_ne_zero)
  have hp : ContinuousAt (fun t => A.act t z.1) 0 :=
    (A.joint.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hw : A.act 0 z.1 ∈ (tsupport η)ᶜ := by rw [A.zero]; exact hz
  have hh : readField A b η F z = 0 := pair_zero A b he hz _
  rw [hh]
  apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [hp ((isClosed_tsupport η).isOpen_compl.mem_nhds hw)] with t ht
  rw [readField,pair_zero A b he (z := lift A z t) ht]
  rfl

/-- Every weighted smooth local field defines
a pair in the original subspace before taking the closure. -/
theorem field_realized (hb : full b) (he : ContMDiff I₃ I₁ ∞ η)
    (hs : tsupport η ⊆ b.source) (hf : ContDiff ℝ ∞ F) :
    ∃ f ∈ realizable A, ∀ z : unitVectors A, f z = readField A b η F z.val := by
  have he' : ContMDiff I₃ I₁ 1 η := he.of_le (by simp)
  let f : C(↥(unitVectors A), ℝ × ℝ) :=
    ⟨fun z => readField A b η F z.val,
      (field_continuous A hb he' hs hf).comp continuous_subtype_val⟩
  refine ⟨f,⟨localized b η F,local_regular A hb he hs hf,fun z =>
    ⟨local_diagonal A b η F _,?_⟩⟩,fun _ => rfl⟩
  suffices h : HasDerivAt (fun t => (readField A b η F (lift A z.val t)).1)
      (readField A b η F z.val).2 0 by
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun t =>
      local_diagonal A b η F (lift A z.val t))
  exact field_curve A hb he' hs (hf.of_le (by simp)).contDiffOn _

end Flows.Anosov.Smoothing
end
