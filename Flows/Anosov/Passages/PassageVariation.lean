module

public import Flows.Anosov.Passages.PassageStep

/-! # Variation of the scalar derivatives -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Passage.Itinerary
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {η m H : ℝ} {n i : ℕ} {z w : Coordinates} (S : Itinerary A n)

/-- One-step Hölder control.
Exchange one label at a time and apply the estimate to each axis separately. -/
theorem variation (hi : i < n)
    (h : ∀ a, Estimate η m H (S.W i) (S.W (i+1)) a)
    (hz : z ∈ ball (S.center i) (S.radius i)) (hw : w ∈ ball (S.center i) (S.radius i))
    (hu : z ∈ (S.W i).overlap (S.W (i+1))) (hv : w ∈ (S.W i).overlap (S.W (i+1))) :
    DifferentiableAt ℝ (S.f i) z.1.1 ∧ DifferentiableAt ℝ (S.g i) z.1.2 ∧
    m ≤ |deriv (S.f i) z.1.1| ∧ m ≤ |deriv (S.g i) z.1.2| ∧
    |deriv (S.f i) z.1.1 - deriv (S.f i) w.1.1| ≤ H * dist z.1.1 w.1.1 ^ η ∧
    |deriv (S.g i) z.1.2 - deriv (S.g i) w.1.2| ≤ H * dist z.1.2 w.1.2 ^ η := by
  obtain ⟨hf,hg,ha,hb⟩ := S.step_diff hi hz
  obtain ⟨_,_,hc,hd⟩ := S.step_diff hi hw
  obtain ⟨hx,hy⟩ := S.exchange hz hw
  obtain ⟨hm,hr⟩ := h true z hu
  obtain ⟨hm',hr'⟩ := h false z hu
  refine ⟨hf,hg,ha ▸ hm,hb ▸ hm',?_,?_⟩
  · have he := hr w hv _ (((S.step_diff hi hx).2.2.1).trans hc.symm)
    simp only [ha,hc] at he
    simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using he
  have he := hr' w hv _ (((S.step_diff hi hy).2.2.2).trans hd.symm)
  simp only [hb,hd] at he
  simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,max_eq_left dist_nonneg] using he

end Flows.Anosov.Passage.Itinerary
