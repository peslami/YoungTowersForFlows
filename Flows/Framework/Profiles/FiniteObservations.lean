module

public import Flows.Framework.Profiles.ProfileAverage

/-! # Integrating the finite decomposition of a profile -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology
namespace Profile
variable [MeasurableSpace Y] [MeasurableSpace M] {ψ : BorelFlow M} {o : X × Y → M}
    {ν : Measure X} {g : M → ℝ}

/-- Absolute integrability in both steps.
First fix the future and then integrate against its normalized measure. -/
theorem integrable_contribution (u : Profile X Y) (ψ : BorelFlow M) (ho : Measurable o)
    (hn : ν univ = 1) (t : ℝ) (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) :
    (∀ x, Integrable (u.contribution ψ o t g x)) ∧
    Integrable (fun x => ∫ s, u.contribution ψ o t g x s) ν := by
  obtain ⟨R,K,hr,hk,hs,hu⟩ := u.bounded
  exact ⟨fun x => (height_integral ψ ho t hg hb hk hr hs hu x).1,
    (u.observation_bound ψ ho hn t hg hb hk hr hs hu).1⟩

/-- Finite observations.
The finite sum of observations is the observation of the last
average. The signed time and test stay fixed throughout. -/
theorem finite_observations (u : Profile X Y) (ψ : BorelFlow M) (ho : Measurable o)
    (hn : ν univ = 1) (t : ℝ) (hg : Measurable g) (hb : ∀ p, |g p| ≤ L)
    (Q : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), ((u.scaleInput Q i).output Q i).observe ψ o ν t g) =
      (u.average (dyadicWidth Q n) (by unfold dyadicWidth; positivity)).observe ψ o ν t g := by
  let w (i : ℕ) := (u.scaleInput Q i).output Q i
  have hi (i) := (w i).integrable_contribution ψ ho hn t hg hb
  change (∑ i ∈ Finset.range (n+1), ∫ x, ∫ s, (w i).contribution ψ o t g x s ∂volume ∂ν) = _
  rw [← integral_finsetSum _ (fun i _ => (hi i).2)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← integral_finsetSum _ (fun i _ => (hi i).1 x)]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  obtain ⟨R,K,hr,hk,hs,hu⟩ := u.bounded
  have hf := ((hu x).integral (u.slice x) hk hr (hs x)).1.locallyIntegrable
  simp only [w,contribution,output_eq,input_eq,input_output_past,← Finset.sum_mul,
    split_finite hf,average]

end Profile
end
end Flows.Framework
