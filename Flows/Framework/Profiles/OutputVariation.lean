module

public import Flows.Framework.Profiles.OutputContinuity

/-! # Variation under translations and changes of input -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}
open Function
open scoped Topology ENNReal
variable {r Q : ℝ}

/-- Two translated heights.
Order the two displacements before using the Sobolev translation
estimate. The norm depends only on their absolute difference. -/
theorem SobolevLine.two_shifts (h : SobolevLine f) (hk : HeightBound (deriv h.value) K)
    (a b : ℝ) : HeightBound (fun s => f (s+a) - f (s+b)) (|a-b| *K) := by
  rcases lt_trichotomy a b with he|he|he
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr he)]
    apply (h.translation (sub_pos.mpr he) hk).translated (a := -a)
    exact Eventually.of_forall fun s => by rw [sub_neg_eq_add,show s+a+(b-a) = s+b by ring]
  · subst b
    simp [HeightBound]
  rw [abs_of_pos (sub_pos.mpr he)]
  have ht := (h.translation (sub_pos.mpr he) hk).scale (a := -1) (L := (a-b)*K) (by simp)
  apply ht.translated (a := -b)
  exact Eventually.of_forall fun s => by
    rw [sub_neg_eq_add,show s+b+(a-b) = s+a by ring]; ring

/-- Difference commutes with the output.
The two kernel integrals exist at every height. -/
theorem height_output_sub (hf : Integrable f) (hg : Integrable g) (Q : ℝ) (i : ℕ) :
    heightOutput Q i (fun s => f s - g s) =
      fun s => heightOutput Q i f s - heightOutput Q i g s := by
  have he (s : ℝ) : tentAverage (dyadicWidth Q i) (fun t => f t - g t) s =
      tentAverage (dyadicWidth Q i) f s - tentAverage (dyadicWidth Q i) g s := by
    simp only [tentAverage,mul_sub]
    exact integral_sub (tent_product hf.locallyIntegrable _ _) (tent_product hg.locallyIntegrable _ _)
  funext s
  simp only [heightOutput,he]
  split <;> ring

/-- Contribution of each future coordinate.
The profile assumptions give absolute integrability without
choosing a new representative. -/
theorem Profile.height_integrable {X Y : Type*} [MeasurableSpace X] (u : Profile X Y) (x : X) :
    Integrable (u.value x) := by
  obtain ⟨R,K,hr,hk,hs,hu⟩ := u.bounded
  exact ((hu x).integral (u.slice x) hk hr (hs x)).1

/-- Output difference at two futures.
Apply the output norm estimate to the original difference. -/
theorem output_future {X Y : Type*} [MeasurableSpace X] (u : Profile X Y)
    {x z : X} (hb : HeightBound (fun s => u.value x s - u.value z s) K)
    (Q : ℝ) (i : ℕ) :
    HeightBound (fun s => (u.output Q i).value x s - (u.output Q i).value z s) (2*K) := by
  have h := height_output_bound hb ((u.slice x).sub (u.slice z)) Q i
  rw [height_output_sub (u.height_integrable x) (u.height_integrable z)] at h
  simp only [Profile.output_eq]
  exact h

/-- Cost of translating an output.
The derivative norm controls translations at every displacement. -/
theorem output_translation {X Y : Type*} [MeasurableSpace X] (u : Profile X Y)
    {x : X} (hb : HeightBound (u.value x) K) (Q : ℝ) (i : ℕ) (a b : ℝ) :
    HeightBound (fun s => (u.output Q i).value x (s+a) - (u.output Q i).value x (s+b))
      (|a-b| *(4/dyadicWidth Q i*K)) := by
  obtain ⟨h,he⟩ := output_sobolev hb (u.slice x) (u.height_integrable x) Q i
  simp only [Profile.output_eq]
  apply h.two_shifts
  rw [he]
  exact height_output_gradient hb (u.slice x) (u.height_integrable x) Q i

end
end Flows.Framework
