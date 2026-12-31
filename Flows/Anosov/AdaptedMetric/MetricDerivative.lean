module

public import Flows.Anosov.AdaptedMetric.MetricCoefficients
public import Flows.Anosov.Plante.PlanteWeights

/-! # Differentiating weighted local forms -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Smoothing
open Flows.Anosov.Equilibrium
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
local notation "TM" => (fun x : M => TangentSpace I₃ x)
local notation "T" => TangentBundle I₃ M

open Flows.Anosov.Flow Flow.Normal Charts
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
local notation "Iᵖ" => 𝓘(ℝ, Coordinates × Coordinates)
variable {b : Chart M}
open Flow.Plante.ClockAtlas
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

local instance matrixNorm : NormedAddCommGroup LocalForm := inferInstance
local instance matrixSpace : NormedSpace ℝ LocalForm := inferInstance
local instance matrixDerivative : NormedAddCommGroup (Coordinates →L[ℝ] LocalForm) :=
  ContinuousLinearMap.toNormedAddCommGroup


/-- The pair formed by a local coefficient and its first derivative. -/
abbrev Data := LocalForm × (Coordinates →L[ℝ] LocalForm)

def data (F : Coordinates → LocalForm) (x : Coordinates) : Data :=
  (F x,fderiv ℝ F x)

/-- Evaluate the form and differentiate its two
vector arguments and its base point along the tangent flow. -/
def readPair (b : Chart M) (η : M → ℝ) (d : Data) (z : T) : ℝ × ℝ :=
  let v := (localPoint b z).2
  let u := localSpeed A b z
  (η z.1 * d.1 v v,
    Flow.Plante.ClockAtlas.rate A η z.1 * d.1 v v +
      η z.1 * (d.2 u.1 v v + d.1 u.2 v + d.1 v u.2))

def readField (b : Chart M) (η : M → ℝ) (F : Coordinates → LocalForm) (z : T) :=
  readPair A b η (data F (b z.1)) z

/-- The evaluation depends linearly on the local data. -/
theorem pair_sub (b : Chart M) (η : M → ℝ) (d e : Data) (z : T) :
    readPair A b η (d-e) z = readPair A b η d z - readPair A b η e z := by
  ext <;> simp [readPair] <;> ring

theorem lift_zero (z : T) : lift A z 0 = z := by
  have h : A.act 0 = id := funext A.zero
  rw [lift,h,tangentMap_id,id_eq]

/-- Evaluate the derivative by the product and chain rules. -/
theorem field_derivative {η : M → ℝ} {F : Coordinates → LocalForm} {z : T}
    (hb : Smooth b) (he : ContMDiff I₃ I₁ 1 η) (hz : z.1 ∈ b.source)
    (hf : DifferentiableAt ℝ F (b z.1)) :
    HasDerivAt (fun t => (readField A b η F (lift A z t)).1)
      (readField A b η F z).2 0 := by
  have h := local_curve A hb hz
  have hx : b z.1 = (localPoint b (lift A z 0)).1 := by rw [lift_zero]; rfl
  have hm := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h.fst hx
  have hv := ((hm.clm_apply h.snd).clm_apply h.snd)
  have hw := (rate_deriv A he z.1).mul hv
  simp only [Function.comp_def,lift_zero,A.zero,add_apply] at hw
  exact hw

end Flows.Anosov.Smoothing
end
