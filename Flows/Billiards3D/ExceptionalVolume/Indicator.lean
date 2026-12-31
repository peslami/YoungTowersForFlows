import Flows.Billiards3D.ExceptionalVolume.TailReduce
import Flows.Billiards3D.Tangencies.FluxSlab

/-! # From restricted flux to finite sums of radial integrals -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {α K h k M ε : ℝ} {ι : Type*}
local notation "X" => E3 × E3
local notation "m" => T.muFlat (offset T)
variable {A : ℝ → Finset ι → (ι → Set (X)) → Prop} {n₀ : ℕ}

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]

/-- Each summand carries the common reciprocal cell mass and change of area.
The tested subset may depend on both obstacles and the scale. -/
theorem scaled_flux_sum (hT : T.FiniteHorizon) {U : Set (X)}
    (F : Fin T.k → Finset (Label T)) (D : Fin T.k → Label T → Set Y)
    (hd : ∀ i b, MeasurableSet (D i b)) (hh : 0 < h) (hk : 0 < k)
    (hf : (m) (flightBad T (k*h) ∩ U) ≤ (T.cellMeasure univ)⁻¹ *
      ∑' i : Fin T.k, ∑ b ∈ F i, lineMeasure (testedLines T i b (k*h) U))
    (hs : ∀ i, ∀ b ∈ F i, lineMeasure (testedLines T i b (k*h) U) =
      ENNReal.ofReal (2*(k*h)) * ν (D i b)) :
    (m).real (flightBad T (k*h) ∩ U) ≤ h * ∑ j ∈ Finset.univ.sigma F,
      ∫ y, (D j.1 j.2).indicator (fun _ => ((T.cellMeasure univ)⁻¹).toReal * (2*k)) y ∂ν := by
  rw [tsum_fintype,Finset.sum_sigma'] at hf
  have eq : (∑ j ∈ Finset.univ.sigma F, lineMeasure (testedLines T j.1 j.2 (k*h) U)) =
      ∑ j ∈ Finset.univ.sigma F, ENNReal.ofReal (2*(k*h)) * ν (D j.1 j.2) :=
    Finset.sum_congr rfl fun j hj => hs j.1 _ (Finset.mem_sigma.mp hj).2
  rw [eq,← Finset.mul_sum] at hf
  have hm : (T.cellMeasure univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (Table.cell_ne_zero hT)
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hm (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (ENNReal.sum_lt_top.mpr (fun j _ => measure_lt_top ν (D j.1 j.2))).ne)) hf
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at ht
  refine ht.trans_eq ?_
  rw [← mul_assoc,Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator_const _ (hd j.1 j.2),smul_eq_mul,measureReal_def]
  ring

end Flows.Billiards3D.Section.Polygon
end
