module

public import Flows.Anosov.Geometry.Generated
public import Flows.Anosov.Sections.SectionArcBounds

/-! # A uniform bound on the speed along every orbit -/

@[expose] public section
open Set Manifold MeasureTheory Bundle
open scoped ENNReal ContDiff
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- Speed bound. Integrate the length of the
generator over the time interval in either direction. -/
theorem orbit_speed :
    ∃ C : ℝ, 0 < C ∧ ∀ p : M, ∀ s t : ℝ, dist (A.act s p) (A.act t p) ≤ C * |s-t| := by
  let := A.compact
  let := A.smooth
  let := A.metric
  have hc : Continuous (fun x => A.len x (A.X x)) :=
    continuous_iff_continuousAt.mpr fun x => A.len_continuous (A.generator x).continuousAt
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hc.continuousOn
  let K := max 1 C
  have hk : 0 < K := lt_max_of_lt_left one_pos
  refine ⟨K,hk,fun p s t => ?_⟩
  let f := fun t => A.act t p
  have hf : ContMDiff I₁ I₃ 1 f :=
    ((generator_regular A.act A.zero A.X A.generator A.trajectories).of_le
      (show (1 : WithTop ℕ∞) ≤ 3 by decide)).comp
        ((contMDiff_const (c := p)).prodMk contMDiff_id)
  have aux (a b : ℝ) (hab : a ≤ b) : dist (f a) (f b) ≤ K * (b-a) := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk.le (sub_nonneg.mpr hab))).mp
    rw [← edist_dist,A.distance.out]
    refine (riemannianEDist_le_pathELength hf.contMDiffOn rfl rfl hab).trans ?_
    rw [pathELength_eq_lintegral_mfderiv_Ioo]
    have he (t) : ‖mfderiv I₁ I₃ f t 1‖ₑ ≤ ENNReal.ofReal K := by
      unfold f
      rw [(A.trajectories p t).mfderiv,← ofReal_norm]
      change ENNReal.ofReal ‖(1:ℝ) • A.X (A.act t p)‖ ≤ _
      rw [one_smul]
      exact ENNReal.ofReal_le_ofReal ((hC (mem_image_of_mem _ (mem_univ (A.act t p)))).trans
        (le_max_right _ _))
    refine (lintegral_mono (μ := volume.restrict (Ioo a b)) he).trans_eq ?_
    rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,ENNReal.ofReal_mul hk.le]
  rcases le_total s t with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux s t h
  rw [dist_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  exact aux t s h

end Flows.Anosov.Flow
