module

public import Flows.Framework.Profiles.OutputPointwise

/-! # Pointwise estimates in stable heights -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}

open Past Tower
open scoped ENNReal
noncomputable section
open Function
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}

/-- Pointwise regularity of a stable profile.
Use the Hölder inequality without division so that equal futures
are included. The derivative exists at every height. -/
def PointwiseRegular (v : X → ℝ → ℝ) (γ K : ℝ) : Prop :=
  (∀ x, Differentiable ℝ (v x)) ∧ (∀ x s, |v x s| ≤ K) ∧
  (∀ x s, |deriv (v x) s| ≤ K) ∧
  ∀ x z s, |v x s - v z s| ≤ K * dist x z ^ γ

omit [MetricSpace X] [MetricSpace Y] [MeasurableSpace Y] in
/-- Future variation at a common height.
Apply the pointwise estimate to the difference of the inputs. -/
theorem output_pointwise_future {x z : X}
    (hd : HeightBound (fun t => u.value x t - u.value z t) L)
    (hq : 0 ≤ Q) (j : ℕ) (s : ℝ) :
    |heightOutput Q j (u.value x) s - heightOutput Q j (u.value z) s| ≤
      4/(dyadicWidth Q j)^2*L := by
  have hi := u.height_integrable x
  have hj := u.height_integrable z
  have h := (output_pointwise (f := fun t => u.value x t - u.value z t)
    ((u.slice x).sub (u.slice z)) (hi.sub hj) hd hq j s).1
  rw [height_output_sub hi hj] at h
  exact h

/-- Changing the future and the height shift.
At fixed height in stable coordinates, first vary the future
with the old shift. Then change the shift at the new future. -/
theorem stable_output_pointwise (T : YoungStructure ψ X Y ι) (hg : 0 < γ) (hg' : γ ≤ T.ζ)
    (hk : 0 < K) (hu : ∀ x, HeightBound (u.value x) K)
    (hd : ∀ x z, HeightBound (fun s => u.value x s - u.value z s) (K*dist x z ^ γ))
    (hq : 0 ≤ Q) (j : ℕ) :
    PointwiseRegular (T.atStable (u.output Q j)).value γ
      (4/(dyadicWidth Q j)^2*K*(1+T.C)) := by
  have he (x) : (T.atStable (u.output Q j)).value x =
      fun s => heightOutput Q j (u.value x) (s+T.B.shift x u.past) := by
    funext s
    simp only [atStable,Profile.output_eq,Profile.output_past]
  have hc : 0 ≤ T.C := by linarith [T.constant]
  have hl := le_mul_of_one_le_right (by positivity : 0 ≤ 4/(dyadicWidth Q j)^2*K)
    (show 1 ≤ 1+T.C by linarith)
  have hb (x) := output_pointwise (u.slice x) (u.height_integrable x) (hu x) hq j
  refine ⟨fun x => (T.stable_output_gradient u Q j x (hu x)).1,?_,?_,?_⟩
  · intro x s
    rw [he]
    exact (hb x _).1.trans hl
  · intro x s
    rw [he,deriv_comp_add_const]
    exact (hb x _).2.trans hl
  intro x z s
  rw [he,he]
  have h₁ := output_pointwise_future (u := u) (hd x z) hq j (s+T.B.shift x u.past)
  have h₂ := output_displacement (u.slice z) (u.height_integrable z) (hu z) hq j
    (s+T.B.shift x u.past) (s+T.B.shift z u.past)
  rw [add_sub_add_left_eq_sub] at h₂
  have hs := (T.regular x z u.past).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge_of_imp dist_nonneg (T.distortion.diameter x z)
      hg' (fun _ hz => by linarith)) hc)
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₃).trans_eq (by ring))

end
end Flows.Framework.YoungStructure
