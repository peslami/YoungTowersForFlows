module

public import Flows.Framework.Obstructions.ObstructionRegular
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Integration of analytic families with an integrable majorant -/

@[expose] public section
open MeasureTheory Set Filter Function Metric
open scoped Topology
namespace Flows.Framework.YoungStructure.Obstruction.Regular
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set ℂ} {f : ℂ → X → ℂ} {H : X → ℝ}

/-- Measurable derivative at a fixed parameter.
Use the slopes on a punctured neighborhood, setting them to zero outside the domain. -/
theorem measurable_derivative (ho : IsOpen U)
    (hd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => f z x) U)
    (hm : ∀ z ∈ U, AEStronglyMeasurable (f z) μ) {z : ℂ} (hz : z ∈ U) :
    AEStronglyMeasurable (fun x => deriv (fun w => f w x) z) μ := by
  classical
  let S := fun (w : ℂ) (x : X) => if w ∈ U then (f w x - f z x) / (w-z) else 0
  have hs (w : ℂ) : AEStronglyMeasurable (S w) μ := by
    by_cases hw : w ∈ U
    · simp only [S,ite_eq_left hw]
      simp only [div_eq_mul_inv]
      exact ((hm w hw).sub (hm z hz)).mul aestronglyMeasurable_const
    simp only [S,ite_eq_right hw]
    exact aestronglyMeasurable_const
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z) hs ?_
  filter_upwards [hd] with x hx
  have ht := hasDerivAt_iff_tendsto_slope.mp
    (hx.differentiableAt (ho.mem_nhds hz)).hasDerivAt
  refine ht.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)] with w hw
  simp only [S,ite_eq_left hw,slope_def_field]

/-- Common local bound for the derivatives.
A ball of half the original radius remains available around each nearby parameter. -/
theorem derivative_majorant (ho : IsOpen U)
    (hd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => f z x) U)
    (hb : ∀ᵐ x ∂μ, ∀ z ∈ U, ‖f z x‖ ≤ H x) {z : ℂ} (hz : z ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ball z r ⊆ U ∧
      ∀ᵐ x ∂μ, ∀ w ∈ ball z r, ‖deriv (fun v => f v x) w‖ ≤ H x / r := by
  obtain ⟨R,hR,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  refine ⟨R/2,half_pos hR,(ball_subset_ball (half_le_self hR.le)).trans hs,?_⟩
  filter_upwards [hd,hb] with x hx hh w hw
  have hi : closedBall w (R/2) ⊆ U :=
    (closedBall_subset_ball' (show R/2 + dist w z < R by linarith [mem_ball.mp hw])).trans hs
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hR)
    (hx.diffContOnCl_ball hi) (fun v hv => hh v (hi (sphere_subset_closedBall hv)))

/-- Differentiation under a uniform integral bound.
Measurability is required only for each fixed parameter. -/
theorem differentiable_integral (ho : IsOpen U)
    (hd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => f z x) U)
    (hm : ∀ z ∈ U, AEStronglyMeasurable (f z) μ) (hi : Integrable H μ)
    (hb : ∀ᵐ x ∂μ, ∀ z ∈ U, ‖f z x‖ ≤ H x) :
    DifferentiableOn ℂ (fun z => ∫ x, f z x ∂μ) U := by
  intro z hz
  obtain ⟨r,hr,hs,he⟩ := derivative_majorant ho hd hb hz
  let D := fun (w : ℂ) (x : X) => deriv (fun v => f v x) w
  have hd' : ∀ᵐ x ∂μ, ∀ w ∈ ball z r, HasDerivAt (fun v => f v x) (D w x) w :=
    hd.mono fun x hx w hw => (hx.differentiableAt (ho.mem_nhds (hs hw))).hasDerivAt
  have hf := hi.mono' (hm _ hz) (hb.mono fun x hx => hx _ hz)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := D)
    (ball_mem_nhds z hr) ((ho.eventually_mem hz).mono hm) hf
    (measurable_derivative ho hd hm hz) he (hi.div_const r) hd').2.differentiableAt.differentiableWithinAt

/-- Integration of a regular family.
One majorant permits both differentiation at each index and joint convergence. -/
theorem integral {g : Option ℕ → ℂ → X → ℂ} (ho : IsOpen U)
    (hr : ∀ᵐ x ∂μ, Regular U (fun n z => g n z x))
    (hm : ∀ n z, z ∈ U → AEStronglyMeasurable (g n z) μ)
    (hb : ∃ H : X → ℝ, Integrable H μ ∧ ∀ᵐ x ∂μ, ∀ n z, z ∈ U → ‖g n z x‖ ≤ H x) :
    Regular U (fun n z => ∫ x, g n z x ∂μ) := by
  obtain ⟨H,hi,he⟩ := hb
  refine ⟨fun n => differentiable_integral ho (hr.mono fun _ hx => hx.diff n)
    (hm n) hi (he.mono fun _ hx => hx n),fun z hz => ?_⟩
  have hu : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z, p.2 ∈ U :=
    tendsto_snd.eventually (ho.eventually_mem hz)
  exact tendsto_integral_filter_of_dominated_convergence (F := fun p : ℕ × ℂ => g (some p.1) p.2)
    H (hu.mono fun p hp => hm (some p.1) _ hp)
    (hu.mono fun p hp => he.mono fun _ hx => hx _ _ hp) hi (hr.mono fun _ hx => hx.joint _ hz)

end
end Flows.Framework.YoungStructure.Obstruction.Regular
