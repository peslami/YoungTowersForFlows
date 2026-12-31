module

public import Flows.Framework.Landing.Landing
public import Flows.Framework.Towers.Realization

/-! # Decay estimates at delayed times -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}
universe v
variable [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {T : YoungStructure ψ X Y ι} {σ : SignedMeasure M} {C A a c δ : ℝ}
variable {μ : Measure M} {P d q t : ℝ} {g : M → ℝ}

/-- Profile mass. Integrate in height and
then against the future marginal. -/
noncomputable def Profile.mass (u : Profile X Y) (ν : Measure X) :=
  ∫ x, ∫ s, u.value x s ∂volume ∂ν

/-- Plaque estimate for flow tests. This is
the part of Proposition 10.1 used for landing. It concerns only
nonnegative times and the specified class of tests. -/
def PlaqueRate (T : YoungStructure ψ X Y ι) (μ : Measure M) (α R P d : ℝ) : Prop :=
  ∀ (u : Profile X Y) (K : ℝ), u.Regular K α R → ∀ L g, FlowTest ψ L g →
    ∀ t : ℝ, 0 ≤ t → |u.observe ψ T.u T.ν t g - u.mass T.ν * (∫ x, g x ∂μ)| ≤
      P * K * L * Real.exp (-d*t)

/-- Normalized mean. A flow test has mean of
absolute value at most one. -/
theorem FlowTest.mean (hg : FlowTest ψ L g) (hm : μ univ = 1) :
    |∫ x, g x ∂μ| ≤ 1 := by
  let _ : IsFiniteMeasure μ := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  rw [← Real.norm_eq_abs]
  simpa [Measure.real,hm] using (norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := 1)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hg.bound x))

/-- Arbitrary delays. A smaller positive rate
works at positive times. At negative times use only the uniform
bounds on the observation and on the mass. -/
theorem PlaqueRate.all_times (h : PlaqueRate T μ α R P d) (hm : μ univ = 1)
    (hq : 0 < q) (hd : q ≤ d) {u : Profile X Y} (hu : u.Regular K α R)
    (hg : FlowTest ψ L g) (t : ℝ) :
    |u.observe ψ T.u T.ν t g - u.mass T.ν * (∫ x, g x ∂μ)| ≤
      max P (2*(1+2*R)) * K * L * Real.exp (-q*t) := by
  let _ := T.phase_borel
  have hk := hu.constant
  have hl := hg.constant
  have hr := hu.radius
  rcases le_total 0 t with ht | ht
  · refine (h u K hu L g hg t ht).trans ?_
    have h₁ : P * K * L ≤ max P (2*(1+2*R)) * K * L := by gcongr; exact le_max_left _ _
    exact mul_le_mul h₁ (Real.exp_le_exp.mpr (by nlinarith)) (by positivity) (by positivity)
  · have ho (f : M → ℝ) (hf : FlowTest ψ L f) :
        |u.observe ψ T.u T.ν t f| ≤ (1+2*R)*K := by
      simpa using (Profile.observation_bound ψ T.unstable_origin T.mass t hf.measurable
        hf.bound hk hr hu.support hu.height).2
    have hm' : |u.mass T.ν| ≤ (1+2*R)*K := by
      simpa [Profile.observe,Profile.mass] using
        (Profile.observation_bound ψ T.unstable_origin T.mass t measurable_const
          (FlowTest.one ψ).bound hk hr hu.support hu.height).2
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have he : 1 ≤ Real.exp (-q*t) := Real.one_le_exp_iff.mpr (by nlinarith)
    calc
      _ ≤ (1+2*R)*K + (1+2*R)*K * 1 :=
        add_le_add (ho g hg) (mul_le_mul hm' (hg.mean hm) (abs_nonneg _) (by positivity))
      _ = 2*(1+2*R)*K*1*1 := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end Flows.Framework
