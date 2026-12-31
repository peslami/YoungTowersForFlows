import Flows.Billiards3D.Landing.HeirPartitionPointwise

/-! # Total variation of the disk coefficients -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Partition

open Angular
open scoped RealInnerProductSpace
variable {P : Params} {ℓ : StdPair} {F : Plane} {u v : E2} {h K : ℝ}

variable {δ R B N : ℝ} {f g : E3 × E3 → ℝ} {z x : E2}
  {s : Finset E2} {m : E2 → E2 → ℝ}

namespace Prepared
variable (a : Prepared P ℓ F h δ R B N f s m)
include a

/-- The pulled disk has unit mass. -/
theorem pull_mass (hz : z ∈ s) : (∫ x, pull F ℓ (m z) x ∂ℓ.chartMeas) = 1 := by
  have he := transfer a.plane a.std ((a.disk z hz).trans (a.sub hz)) (fun _ => 1)
  simpa only [mul_one,(a.unit z hz).total] using he

/-- Integrability in chart coordinates. -/
theorem disk_integrable (hz : z ∈ s) : Integrable (pull F ℓ (m z)) ℓ.chartMeas :=
  pull_integrable a.plane a.std ((a.disk z hz).trans (a.sub hz)) (a.unit z hz)

/-- Finite chart measure. -/
theorem finite : IsFiniteMeasure ℓ.chartMeas :=
  ⟨a.std.toIsGenStdPair.chartMeas_univ.trans_lt ENNReal.one_lt_top⟩

/-- Sum of the absolute coefficients. -/
theorem mass : (∑ z ∈ s, |coeff F ℓ f δ z|) ≤ cost P B N + N := by
  let _ := a.finite
  have hi (z) (hz : z ∈ s) :=
    (a.disk_integrable hz).const_mul |coeff F ℓ f δ z|
  have he := integral_mono_ae (integrable_finsetSum s hi) (integrable_const (cost P B N + N))
    (a.std.toIsGenStdPair.ae_chartMeas.mono fun _ hx => a.mass_point hx)
  rw [integral_finsetSum s hi,integral_const,Measure.real,a.std.toIsGenStdPair.chartMeas_univ,
    ENNReal.toReal_one,one_smul] at he
  refine le_trans (Finset.sum_le_sum ?_) he
  intro z hz
  rw [integral_const_mul,a.pull_mass hz,mul_one]

/-- Uniform bound on the frozen density. -/
theorem value_bound (hz : z ∈ s) : |value F ℓ f z| ≤ 4*(cost P B N + N)/δ^2 := by
  have hh := (Finset.single_le_sum (f := fun z => |coeff F ℓ f δ z|)
    (fun _ _ => abs_nonneg _) hz).trans a.mass
  rw [coeff,abs_mul,abs_of_nonneg (sq_nonneg _)] at hh
  rw [le_div_iff₀ (pow_pos a.width 2)]
  linarith only [hh]

end Prepared

end Flows.Billiards3D.Front.Rotation.Partition
