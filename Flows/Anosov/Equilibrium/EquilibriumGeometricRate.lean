module

public import Flows.Anosov.Equilibrium.EquilibriumEnergyDerivative
public import Flows.Anosov.Geometry.Factors
public import Flows.Anosov.Geometry.Frame

/-! # Geometric potential of the unstable line -/

@[expose] public section
open Set Manifold Filter Bundle MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Flows.Anosov.Flow.Normal
open Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
local notation "Iᵖ" => 𝓘(ℝ, Coordinates × Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {p : M} {x : Coordinates} {t : ℝ}

open Real

/-- Geometric rate.
Divide the negative energy derivative by twice the energy. -/
def geometricRate (A : Flow M) (b : Chart M) (z : Coordinates × Coordinates) :=
  -energyRate A b z / (2 * chartEnergy A b z)

/-- Unstable potential.
Take the negative logarithmic derivative of unstable expansion. -/
def potential (A : Flow M) (p : M) :=
  -deriv (fun t => log (A.un t p)) 0

/-- Logarithmic derivative.
Differentiate along any nonzero unstable vector. -/
theorem log_derivative (A : Flow M) (hb : Smooth b) (hp : p ∈ b.source)
    {v : TangentSpace I₃ p} (hv : v ∈ A.unstable p) (hn : v ≠ 0) :
    HasDerivAt (fun t => log (A.un t p)) (-geometricRate A b (b p,coords b p v)) 0 := by
  have he : A.tangentEnergy p v 0 = A.len p v ^ 2 := by
    rw [tangentEnergy,A.factor_spec A.unstable_line _ _ _ hv,A.factor_zero,one_mul]
  have h₀ : 0 < A.len p v := A.len_pos p hn
  have hne : A.tangentEnergy p v 0 ≠ 0 := by rw [he]; positivity
  have h := (((energy_derivative A hb hp v).log hne).div_const 2).sub_const (log (A.len p v))
  rw [he] at h
  rw [geometricRate,energy_coords A hb hp,neg_div,neg_neg,mul_comm (2:ℝ),← div_div]
  apply h.congr_of_eventuallyEq
  filter_upwards with t
  change log (A.un t p) = log (A.tangentEnergy p v t) / 2 - log (A.len p v)
  rw [tangentEnergy,A.factor_spec A.unstable_line t p v hv,log_pow,
    log_mul (A.factor_pos A.unstable_line t p).ne' h₀.ne']
  unfold un
  push_cast
  ring

/-- Potential in coordinates.
Evaluate the rate on an unstable direction. -/
theorem potential_coords (A : Flow M) (hb : Smooth b) (hp : p ∈ b.source)
    {v : TangentSpace I₃ p} (hv : v ∈ A.unstable p) (hn : v ≠ 0) :
    potential A p = geometricRate A b (b p,coords b p v) := by
  rw [potential,(log_derivative A hb hp hv hn).deriv,neg_neg]

/-- Geometric potential.
Verify the defining formula on the entire unstable line. -/
theorem potential_geometric (A : Flow M) : ∀ x, ∀ v ∈ A.unstable x, v ≠ 0 →
    HasDerivAt (fun t => Real.log (A.len (A.act t x) (A.push t x v) / A.len x v))
      (-potential A x) 0 := by
  intro p v hv hn
  obtain ⟨u,w,h⟩ := A.axes_exists p
  obtain ⟨b,hp,hb,_⟩ := frame (Or.inl h)
  rw [potential_coords A hb hp hv hn]
  apply (log_derivative A hb hp hv hn).congr_of_eventuallyEq
  filter_upwards with t
  rw [A.factor_spec A.unstable_line t p v hv,mul_div_cancel_right₀ _ (A.len_pos _ hn).ne']
  rfl

/-- Regularity off the zero section.
Use differentiability of the energy and the tangent flow. -/
theorem rate_regular (A : Flow M) (hb : Smooth b) {z : Coordinates × Coordinates}
    (hz : z.1 ∈ b.target) (hn : chartEnergy A b z ≠ 0) :
    ContDiffAt ℝ 1 (geometricRate A b) z := by
  have he := chart_energy_regular A hb (z := z) hz
  have hv := velocity_regular A hb hz
  have hr : ContDiffAt ℝ 1 (energyRate A b) z :=
    (he.fderiv_right (m := 1) le_rfl).clm_apply
      (((hv.of_le (by decide)).comp z contDiffAt_fst).prodMk
        (((hv.fderiv_right le_rfl).comp z contDiffAt_fst).clm_apply contDiffAt_snd))
  exact hr.neg.div (contDiffAt_const.mul (he.of_le (by decide))) (mul_ne_zero two_ne_zero hn)

end Flows.Anosov.Flow.Normal
