module

public import Flows.Anosov.Scales.ScalesFullOneEnd
public import Flows.Anosov.Scales.VisitsWitness

/-! # Projection of the cutoff level -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}


variable {F χ : M → ℝ} {η H : ℝ} {φ : ℝ → ℝ}

/-- Projected support.
Take the unstable labels of the compact support. -/
theorem projected_support (hs : tsupport χ ⊆ U.core) :
    let X := fun p => (U.b p).1.1
    let Z := X '' tsupport χ
    IsCompact Z ∧ Z ⊆ ball (0:ℝ) U.r ∧ X '' {p | 0 < χ p} ⊆ Z :=
  ⟨(compact_projection (isClosed_tsupport χ) hs).1,
    (compact_projection (isClosed_tsupport χ) hs).2,
    image_mono fun _ hp => subset_closure (show _ ∈ Function.support χ from ne_of_gt hp)⟩

/-- Projected level.
Compare the integral on each projected label to the cutoff threshold. -/
theorem projected_level (hη : 0 < η) (hF : Framework.HolderControl F η H)
    (hφ : ∀ᶠ u in 𝓝[≥] (0:ℝ), φ u = 0) {y : ℝ} (hy : y ∈ labels U) (t : ℝ) :
    ∃ C₀ B : ℝ, 0 < C₀ ∧ 0 < B ∧ ∀ c ≥ C₀, ∀ χ : M → ℝ, tsupport χ ⊆ U.core →
      let X := fun p => (U.b p).1.1
      let Z := X '' (tsupport χ ∩ {p | improper A F p ≤ ENNReal.ofReal c})
      IsCompact Z ∧ Z ⊆ ball (0:ℝ) U.r ∧
        X '' {p | 0 < visits A F χ φ p} ⊆ Z ∧
        ∀ x ∈ Z, improper A F (strong (outer_origin U) ((x,y),t)) ≤ ENNReal.ofReal (B*c) := by
  obtain ⟨C₀,hC,hc⟩ := cutoff_bound hφ
  obtain ⟨B,hB,hb⟩ := core_improper hη hF hy t
  refine ⟨C₀,B,hC,hB,?_⟩
  intro c hcc χ hs X Z
  obtain ⟨hZ,hi⟩ := compact_projection
    ((isClosed_tsupport χ).inter (closed_level A (hF.continuous hη) (ENNReal.ofReal c)))
    (inter_subset_left.trans hs)
  refine ⟨hZ,hi,image_mono ?_,?_⟩
  · intro p hp
    have hu : χ p * φ (reciprocal A F p) ≠ 0 := ne_of_gt hp
    refine ⟨subset_closure (show p ∈ Function.support χ from left_ne_zero_of_mul hu),?_⟩
    exact (hc (improper A F p) (right_ne_zero_of_mul hu)).trans (ENNReal.ofReal_le_ofReal hcc)
  rintro _ ⟨p,⟨hp,hp'⟩,rfl⟩
  rw [ENNReal.ofReal_mul hB.le]
  exact (hb p (hs hp)).trans (mul_le_mul_right hp' _)

end Flows.Anosov.Visits
