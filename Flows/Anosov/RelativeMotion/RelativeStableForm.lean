module

public import Flows.Anosov.RelativeMotion.RelativePullback

/-! # Signed coefficients in an adapted disk -/

@[expose] public section
open Set Filter Real Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {n i : ℕ} {S : Itinerary A n} {z : Coordinates}

/-- Unstable coefficient.
Use the negative of the annihilating form on the first coordinate vector. -/
def horizontal (U : Box A) (x y : ℝ) := -(A.coefficients U.b).P x y
/-- Stable coefficient.
Use the same sign convention on the second coordinate vector. -/
def vertical (U : Box A) (x y : ℝ) := -(A.coefficients U.b).Q x y

/-- Stable transport for a single step.
Retain the positive sign of the time derivative. -/
theorem step_vertical (hi : i < n) (hz : z ∈ ball (S.center i) (S.radius i)) :
    vertical (S.W i) z.1.1 z.1.2 = Mixed.dy (S.a i) z.1 +
      deriv (S.g i) z.1.2 * vertical (S.W (i+1)) (S.f i z.1.1) (S.g i z.1.2) := by
  have hd := S.overlap i hi hz
  have ht := form_flight (S.W i).adapted (S.W (i+1)).adapted hd (0,1)
  have hf := flight_diff (S.W i).adapted (S.W (i+1)).adapted hd
  obtain ⟨ha,hb,_⟩ := S.step_diff hi hz
  have he := Passage.projected hf ha hb
    ((isOpen_ball.eventually_mem hz).mono (fun _ hw => S.step hi hw)) ((0,1),0)
  dsimp only at ht
  rw [he,S.step hi hz] at ht
  simp [Circulation.Form.linear] at ht
  rw [vertical,vertical,dy_time hi hz]
  change -A.pull (S.W i).b z.1 (0,1) = _
  rw [ht]
  ring

/-- Transport on realized labels.
Include points at the boundary of the passage. -/
theorem vertical_at (hi : i < n) {x y : ℝ} (h : (x,y) ∈ S.realized i) :
    vertical (S.W i) x y = Mixed.dy (S.a i) (x,y) +
      deriv (S.g i) y * vertical (S.W (i+1)) (S.f i x) (S.g i y) := by
  obtain ⟨z,_,hz,he⟩ := S.in_overlap hi h
  have hh := step_vertical hi hz
  rw [he] at hh
  exact hh

end Flows.Anosov.Relative
