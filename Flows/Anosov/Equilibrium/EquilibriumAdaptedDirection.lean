module

public import Flows.Anosov.Equilibrium.EquilibriumCompactHolder
public import Flows.Anosov.Plante.CircuitLine

/-! # The unstable line in two charts -/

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

variable {d : Chart M}
open Flows.Anosov.Flow.Adapted

/-- Adapted direction.
Lift the unit horizontal vector. -/
def adaptedDirection (A : Flow M) (d : Chart M) (z : Coordinates) : Coordinates :=
  ((1,0),-(A.coefficients d).P z.1.1 z.1.2)

/-- Direction in a smooth chart.
Apply the derivative of the coordinate change. -/
def directionInChart (A : Flow M) (b d : Chart M) (z : Coordinates) :=
  ((b ∘ d.symm) z,fderiv ℝ (b ∘ d.symm) z (adaptedDirection A d z))

/-- Unstable vector.
Verify the tangent and nonvanishing conditions. -/
theorem unstable_input (hd : A.Adapted d) (hx : x ∈ d.target) :
    let w := mfderiv Iᶜ I₃ d.symm x (adaptedDirection A d x)
    w ∈ A.unstable (d.symm x) ∧ w ≠ 0 := by
  intro w
  have hw : chartVector d (d.symm x) w = adaptedDirection A d x := hd.right hx _
  refine ⟨(hd.unstable (d.map_target hx)).mpr ⟨?_,?_⟩,?_⟩
  · rw [hd.coordinates (d.map_target hx),hw,d.right_inv hx]
    simp [adaptedDirection,Circulation.Form.linear]
  · rw [hw]
    rfl
  intro h
  rw [h,chartVector,map_zero] at hw
  have he := congrArg (fun z : Coordinates => z.1.1) hw
  exact zero_ne_one he

/-- Rate in coordinates.
Read the potential at the lifted vector. -/
theorem rate_in_chart (hb : Smooth b) (hd : A.Adapted d)
    (hx : x ∈ d.target) (hp : d.symm x ∈ b.source) :
    potential A (d.symm x) = geometricRate A b (directionInChart A b d x) ∧
      0 < chartEnergy A b (directionInChart A b d x) := by
  let w := mfderiv Iᶜ I₃ d.symm x (adaptedDirection A d x)
  have hm := (hb.1.contMDiffAt (b.open_source.mem_nhds hp)).mdifferentiableAt (by decide)
  have he := mfderiv_comp_apply x hm (hd.back hx) (adaptedDirection A d x)
  rw [mfderiv_eq_fderiv] at he
  have hw : directionInChart A b d x =
      (b (d.symm x),(coords b (d.symm x) w : Coordinates)) := Prod.ext rfl he
  obtain ⟨hv,hn⟩ := unstable_input hd hx
  rw [hw]
  exact ⟨potential_coords A hb hp hv hn,
    (pow_pos (A.len_pos _ hn) 2).trans_eq (energy_coords A hb hp w).symm⟩

end Flows.Anosov.Flow.Normal
