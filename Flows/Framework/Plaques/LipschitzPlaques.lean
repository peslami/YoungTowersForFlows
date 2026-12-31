module

public import Flows.Framework.Mixing.ComplexCorrelation
public import Flows.Framework.Mixing.RegularLabels

/-! # Lipschitz observations at arbitrary elapsed times -/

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
variable {B : Type v} [MeasurableSpace B] {m : Measure B} {U : ProfileFamily B X Y}
variable {f : M → ℝ} {β γ J : ℝ}

/-- Regular plaque decay. The common bound
for the test and its Lipschitz constant is equivalent up to a
factor of two to the sum of these bounds. -/
def LipschitzPlaqueRate (T : YoungStructure ψ X Y ι) (μ : Measure M) (α R P d : ℝ) : Prop :=
  ∀ (u : Profile X Y) (K : ℝ), u.Regular K α R → ∀ L g, HolderControl g 1 L →
    ∀ t : ℝ, |u.observe ψ T.u T.ν t g - u.mass T.ν * (∫ x, g x ∂μ)| ≤
      P * K * L * Real.exp (-d*t)

/-- Restriction to flow tests. A flow test has
both spatial bounds with the prescribed constant. -/
theorem FlowTest.holder (hg : FlowTest ψ L g) : HolderControl g 1 L where
  nonneg := zero_le_one.trans hg.constant
  bound x := by rw [Real.norm_eq_abs]; exact (hg.bound x).trans hg.constant
  variation x y := by rw [Real.norm_eq_abs,Real.rpow_one]; exact hg.space x y

/-- Plaque decay for landing. Restrict the
class of tests and the time interval. -/
theorem LipschitzPlaqueRate.flow (h : LipschitzPlaqueRate T μ α R P d) :
    PlaqueRate T μ α R P d := fun u K hu L g hg t _ => h u K hu L g hg.holder t

/-- Decreasing the rate. For a negative
observation time, use the uniform height bound in place of
the original exponential estimate. -/
theorem LipschitzPlaqueRate.reduce (h : LipschitzPlaqueRate T μ α R P d)
    (hm : μ univ = 1) (hq : 0 < q) (hd : q ≤ d) :
    LipschitzPlaqueRate T μ α R (max P (2*(1+2*R))) q := by
  intro u K hu L g hg t
  let _ := T.phase_borel
  have hk := hu.constant
  have hl := hg.nonneg
  have hr := hu.radius
  rcases le_total 0 t with ht | ht
  · refine (h u K hu L g hg t).trans ?_
    exact mul_le_mul (by gcongr; exact le_max_left _ _)
      (Real.exp_le_exp.mpr (by nlinarith)) (by positivity) (by positivity)
  · have ho : |u.observe ψ T.u T.ν t g| ≤ (1+2*R)*K*L := by
      simpa only [abs_of_nonneg hl] using (Profile.observation_bound ψ T.unstable_origin
        T.mass t (hg.continuous one_pos).measurable
        (fun x => (show |g x| ≤ L by simpa using hg.bound x))
        hk hr hu.support hu.height).2
    have hm' : |u.mass T.ν| ≤ (1+2*R)*K := by
      simpa [Profile.observe,Profile.mass] using
        (Profile.observation_bound ψ T.unstable_origin T.mass t measurable_const
          (FlowTest.one ψ).bound hk hr hu.support hu.height).2
    have he : 1 ≤ Real.exp (-q*t) := Real.one_le_exp_iff.mpr (by nlinarith)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have hg' : |∫ x, g x ∂μ| ≤ L := by simpa using mean_bound hm hg.bound
    calc
      _ ≤ (1+2*R)*K*L + (1+2*R)*K*L :=
        add_le_add ho (mul_le_mul hm' hg' (abs_nonneg _) (by positivity))
      _ = 2*(1+2*R)*K*L*1 := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end Flows.Framework
