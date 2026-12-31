module

public import Flows.Anosov.Plante.PlanteReturn

/-! # A compact global section under joint integrability -/

@[expose] public section
open Set Filter Metric Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Flow
open Plante
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- For Lemma 11.3. Existence of a global section.
Use the integer level and its continuous return time bounded away from zero. -/
theorem JointlyIntegrable.global_section (hj : A.JointlyIntegrable) :
    ∃ (S : Set M) (R : S ≃ₜ S) (r : M → ℝ) (a : ℝ), IsCompact S ∧
      0 < a ∧ Continuous r ∧ (∀ p, r p ∈ Icc a 1) ∧
      (∀ p : S, (R p).val = A.act (r p.val) p ∧
        ∀ t : ℝ, 0 < t → A.act t p ∈ S → r p.val ≤ t) ∧
      ∀ q, ∃ p ∈ S, ∃ t ∈ Ico 0 (r p), A.act t p = q := by
  obtain ⟨ι,hi,F⟩ := clock_atlas hj
  obtain ⟨F⟩ := F
  obtain ⟨G⟩ := F.integral
  refine ⟨G.level 0,G.firstReturn,fun p => G.time p 1,1/G.D,G.level_compact 0,
    one_div_pos.mpr (zero_lt_one.trans_le G.lower),?_,fun p => (G.time_one p).2,G.first,?_⟩
  · exact G.time_continuous.comp (f := fun p : M => (p,1)) (continuous_id.prodMk continuous_const)
  intro q
  obtain ⟨p,hp,u,hu,he⟩ := G.reaches q
  refine ⟨p,hp,G.time p u,⟨(G.elapsed_strict p).le_iff_le.mp ?_,
    (G.elapsed_strict p).lt_iff_lt.mp ?_⟩,he⟩
  · rw [G.elapsed_zero,G.time_spec]
    exact hu.1
  rw [G.time_spec,G.time_spec]
  exact hu.2

end Flows.Anosov.Flow
