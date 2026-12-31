module

public import Flows.Anosov.Records.ScalesAtlasData
public import Flows.Anosov.Records.RecordsBlockEnlargement
public import Flows.Anosov.Scales.VisitsProjectedLevel
public import Flows.Anosov.Visits.VisitsMeasuredLabel

/-! # The cutoff on a reference arc -/

@[expose] public section
open Set MeasureTheory Real Metric Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Visits Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} {x y u : ℝ}

/-- Reference time.
Write the strong origin on a translated coordinate arc. -/
theorem phase_arc (hx : x ∈ labels U) (hy : y ∈ labels U) (hu : u ∈ labels U) (t : ℝ) :
    strong (outer_origin U) ((u,y),t) =
      A.act (t+(outer_origin U).u x y) (arc U x y u) := by
  have h₁ : (x,y) ∈ closedBall (0:ℝ × ℝ) (2*U.r) := by
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le (mem_closedBall.mp hx) (mem_closedBall.mp hy)
  have h₂ : (u,y) ∈ closedBall (0:ℝ × ℝ) (2*U.r) := by
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le (mem_closedBall.mp hu) (mem_closedBall.mp hy)
  exact (disk_translate hx hu hy t).trans (congrArg _
    ((lifted_origin hx hy u).2 (U.short _ h₁ _ h₂).1.1.last))

variable {F : M → ℝ} {η H : ℝ} {φ : ℝ → ℝ}

/-- Reference sublevel.
Control the initial level on the support of the projected cutoff. -/
theorem reference_level (hη : 0 < η) (hF : Framework.HolderControl F η H)
    (hφ : ∀ᶠ u in 𝓝[≥] (0:ℝ), φ u = 0) (hy : y ∈ labels U) (t : ℝ) :
    ∃ C₀ > 0, ∀ c ≥ C₀, ∀ χ : M → ℝ, tsupport χ ⊆ U.core →
      let X := fun p => (U.b p).1.1
      let Z := X '' (tsupport χ ∩ {p | improper A F p ≤ ENNReal.ofReal c})
      IsCompact Z ∧ X '' {p | 0 < visits A F χ φ p} ⊆ Z ∧
        ∀ I : ArcCell, Z ⊆ interior I.closed → ∀ x ∈ labels U, ∃ b > 0,
          Z ⊆ level A F I (A.act (t+(outer_origin U).u x y) ∘ arc U x y) b := by
  obtain ⟨C₀,B,h₁,h₂,g⟩ := projected_level hη hF hφ hy t
  refine ⟨C₀,h₁,?_⟩
  intro c hc χ hχ X Z
  obtain ⟨hk,hi,hg,hw⟩ := g c hc χ hχ
  refine ⟨hk,hg,?_⟩
  intro I hZ x hx
  refine ⟨B*c,mul_pos h₂ (h₁.trans_le hc),?_⟩
  intro u hu
  have hI : u ∈ interior (Icc I.left I.right) := hZ hu
  rw [interior_Icc] at hI
  refine ⟨Ioo_subset_Ico_self hI,?_⟩
  have hw' := hw u hu
  rw [phase_arc hx hy (inner_labels U (hi hu))] at hw'
  exact hw'

end Flows.Anosov.Records
