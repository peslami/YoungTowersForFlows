module

public import Flows.Anosov.Visits.VisitsReferenceSquare

/-! # Visit integrals at fixed unstable label -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F χ : M → ℝ} {η H G a : ℝ} {K : ℝ≥0} {φ : ℝ → ℝ}

/-- Uniform comparison.
Apply stable contraction and bounded changes of time origin. -/
theorem Cutoff.box_total (h : Cutoff K φ) (hχ : Visit χ)
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hh : Framework.HolderControl χ η G)
    {y : ℝ} (hy : y ∈ labels U) (t T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ labels U, ∀ z ∈ labels U, ∀ s : ℝ, |s| ≤ T →
    ∀ τ : ℝ, 0 ≤ τ →
      |total A (visits A F χ φ) τ (strong (outer_origin U) ((x,z),s)) -
        total A (visits A F χ φ) τ (strong (outer_origin U) ((x,y),t))| ≤ C := by
  obtain ⟨D,hD,hd⟩ := h.stable hχ A hh hF hη
  obtain ⟨B,hB,hb⟩ := disk_bound U 0
  obtain ⟨L,hL,hl⟩ := disk_bound U t
  have hv := h.visit hχ A (hF.continuous hη)
  refine ⟨D + 2*(T+B) + 2*(L+1),by positivity,?_⟩
  intro x hx z hz s hs τ hτ
  let R := outer_origin U
  let r := A.advance U.b (x,z) (x,y) 0
  have h₁ : (x,z) ∈ closedBall (0:ℝ × ℝ) (2*U.r) := by
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le (mem_closedBall.mp hx) (mem_closedBall.mp hz)
  have h₂ : (x,y) ∈ closedBall (0:ℝ × ℝ) (2*U.r) := by
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le (mem_closedBall.mp hx) (mem_closedBall.mp hy)
  obtain ⟨hu,hr⟩ := U.short _ h₁ _ h₂
  have h₃ := hd U.b (x,z) (x,y) 0 U.adapted hu rfl τ hτ
  have h₄ := hv.translate A τ (s+R.u x z) (disk U.b (x,z))
  have h₅ := hv.translate A τ (t+R.u x y-r) (U.b.symm ((x,y),r))
  have hp : |s+R.u x z| ≤ T+B :=
    (abs_add_le _ _).trans (add_le_add hs (by simpa [R] using hb x hx z hz))
  have hq : |t+R.u x y-r| ≤ L+1 :=
    (abs_sub _ _).trans (add_le_add (hl x hx y hy) hr.le)
  rw [U.adapted.2.2.2.1 _ _ hu.1.last, A.add,sub_add_cancel] at h₅
  rw [U.adapted.2.2.2.1 _ _ hu.1.last] at h₃
  simp only [strong,Heights.oU,A.add,disk,R] at h₄ h₅ hp hq ⊢
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h₃,abs_le.mp h₄,abs_le.mp h₅,hp,hq]

end Flows.Anosov.Visits
