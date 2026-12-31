module

public import Flows.Anosov.AdaptedMetric.MetricRealize

/-! # Uniform approximation over the original unit vectors -/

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

/-- Lemma 35a. Use compactness before specifying the perturbation space. -/
theorem uniform_zero {E X : Type} [NormedAddCommGroup E] [TopologicalSpace X]
    {K : Set X} {g : E → X → ℝ × ℝ} {ε : ℝ} (hk : IsCompact K)
    (hg : Continuous (Function.uncurry g)) (hz : ∀ x, g 0 x = 0) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : E, ‖d‖ < δ → ∀ x ∈ K, ‖g d x‖ < ε := by
  have h : ∀ᶠ d : E in 𝓝 0, ∀ x ∈ K, ‖g d x‖ < ε := by
    apply hk.eventually_forall_of_forall_eventually
    intro x _
    have hh : ‖Function.uncurry g (0,x)‖ < ε := by rwa [Function.uncurry_apply_pair,hz,norm_zero]
    exact (hg.norm.continuousAt (x := (0,x))).eventually (gt_mem_nhds hh)
  obtain ⟨δ,hd,hh⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨δ,hd,fun d h' => hh (by rwa [Metric.mem_ball,dist_zero_right])⟩

/-- Small coefficient and derivative errors give small
weighted errors simultaneously on the entire unit bundle. -/
theorem uniform_pair (hb : full b) (he : ContMDiff I₃ I₁ 1 η)
    (hs : tsupport η ⊆ b.source) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : Data, ‖d‖ < δ → ∀ z ∈ unitVectors A, ‖readPair A b η d z‖ < ε := by
  refine uniform_zero (g := readPair A b η) (compact_units A) (pair_continuous A hb he hs)
    (fun z => ?_) hε
  simpa only [sub_self] using pair_sub A b η 0 0 z

/-- A fixed neighborhood works for every local
coefficient and every smooth weight supported there. -/
theorem approximate_field (hb : full b) {p : M} (hp : p ∈ b.source) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ b.source ∧
      ∀ (F : Coordinates → LocalForm), ContDiffOn ℝ 1 F b.target →
        ∀ (η : M → ℝ), ContMDiff I₃ I₁ ∞ η → tsupport η ⊆ U →
          ∀ f : C(↥(unitVectors A), ℝ × ℝ),
            (∀ z : unitVectors A, f z = readField A b η F z.val) →
              f ∈ (realizable A).topologicalClosure := by
  obtain ⟨W,hw,_,h⟩ := approximate_near (F := LocalForm) b.open_target (b.map_source hp)
  obtain ⟨U,hu,ho,hp'⟩ := mem_nhds_iff.mp
    (inter_mem (b.open_source.mem_nhds hp) ((b.continuousAt hp) hw))
  refine ⟨U,ho,hp',fun _ hx => (hu hx).1,?_⟩
  intro F hf η he hs f hfn
  have hs' : tsupport η ⊆ b.source := fun _ hx => (hu (hs hx)).1
  have he' : ContMDiff I₃ I₁ 1 η := he.of_le (by simp)
  let : CompactSpace (unitVectors A) := isCompact_iff_compactSpace.mp (compact_units A)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := uniform_pair A hb he' hs' hε
  obtain ⟨G,hG,hg⟩ := h F hf (δ/2) (half_pos hδ)
  obtain ⟨g,hg',heq⟩ := field_realized A hb he hs' hG
  refine ⟨g,hg',(ContinuousMap.dist_lt_iff hε).mpr fun z => ?_⟩
  rw [hfn,heq]
  by_cases hz : z.val.1 ∈ tsupport η
  · obtain ⟨ha,hb'⟩ := hg _ (hu (hs hz)).2
    have hc : ‖data F (b z.val.1) - data G (b z.val.1)‖ < δ := by
      rw [← dist_eq_norm,Prod.dist_eq,max_lt_iff]
      exact ⟨(dist_comm _ _).trans_lt (ha.trans_lt (half_lt_self hδ)),
        (dist_comm _ _).trans_lt (hb'.trans_lt (half_lt_self hδ))⟩
    rw [dist_eq_norm,readField,readField,← pair_sub]
    exact hd _ hc _ z.property
  rw [readField,readField,pair_zero A b he' hz,pair_zero A b he' hz,dist_self]
  exact hε

end Flows.Anosov.Smoothing
end
