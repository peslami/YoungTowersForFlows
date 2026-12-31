module

public import Flows.Anosov.Passages.PassageConstants

/-! # Scalar derivatives in step coordinates -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage.Itinerary
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {η m H : ℝ} {n i : ℕ} {z w : Coordinates} (S : Itinerary A n)

/-- Derivative at a point of the step ball.
Identify each coefficient using the separated coordinate formula. -/
theorem step_diff (hi : i < n) (hz : z ∈ ball (S.center i) (S.radius i)) :
    let D := fderiv ℝ (flight A (S.W i).b (S.W (i+1)).b 1) z
    DifferentiableAt ℝ (S.f i) z.1.1 ∧ DifferentiableAt ℝ (S.g i) z.1.2 ∧
      coefficient true D = deriv (S.f i) z.1.1 ∧ coefficient false D = deriv (S.g i) z.1.2 := by
  have hf := flight_diff (S.W i).adapted (S.W (i+1)).adapted (S.overlap i hi hz)
  have he : ∀ᶠ y in 𝓝 z, (flight A (S.W i).b (S.W (i+1)).b 1 y).1 =
      (S.f i y.1.1,S.g i y.1.2) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact S.step hi hy
  exact ⟨(scalar_diff hf he).1,(scalar_diff hf he).2,coefficients hf he⟩

/-- Exchange of labels.
The maximum norm allows the exchange of either horizontal coordinate within a ball. -/
theorem exchange (hz : z ∈ ball (S.center i) (S.radius i))
    (hw : w ∈ ball (S.center i) (S.radius i)) :
    ((w.1.1,z.1.2),z.2) ∈ ball (S.center i) (S.radius i) ∧
    ((z.1.1,w.1.2),z.2) ∈ ball (S.center i) (S.radius i) := by
  simp only [mem_ball,Prod.dist_eq,max_lt_iff] at hz hw ⊢
  exact ⟨⟨⟨hw.1.1,hz.1.2⟩,hz.2⟩,⟨⟨hz.1.1,hw.1.2⟩,hz.2⟩⟩

end Flows.Anosov.Passage.Itinerary
