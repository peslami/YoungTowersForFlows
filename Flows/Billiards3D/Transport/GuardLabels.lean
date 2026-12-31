import Flows.Billiards3D.Transport.GuardRotated
import Flows.Billiards3D.Transport.GuardShift

/-! # The two endpoints and the integrated tilt on a common label space -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

variable {d : ℝ} {Ω : Type} [MeasurableSpace Ω]
/-- Two endpoint copies of the starting plane. -/
def endpointMeasure (z : E2) (d : ℝ) (plus minus : E2 → Ω) :=
  let ν := ENNReal.ofReal (d^2)⁻¹ • volume.restrict (ball z d)
  ν.map plus + ν.map minus

/-- Area divided by the squared radius. -/
def planeLabels (z : E2) (d : ℝ) :=
  ENNReal.ofReal (d^2)⁻¹ • volume.restrict (ball z d)

/-- Intermediate tilt with plane area. -/
def interiorLabels (z : E2) (d : ℝ) :=
  (planeLabels z d).prod (volume.restrict (Ioo (0:ℝ) 1))

/-- The two endpoints and the intermediate tilt. -/
def diskLabels (z : E2) (d : ℝ) :=
  endpointMeasure z d (fun u => (u,(1:ℝ))) (fun u => (u,(0:ℝ))) + interiorLabels z d

/-- Mass of a plane copy. -/
theorem plane_mass (z : E2) (hd : 0 < d) : planeLabels z d univ = ENNReal.ofReal Real.pi := by
  rw [planeLabels,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    ← ofReal_measureReal,volume_real_ball z hd,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- Total mass independent of scale. -/
theorem label_mass (z : E2) (hd : 0 < d) :
    diskLabels z d univ = ENNReal.ofReal (3*Real.pi) := by
  have hm : IsFiniteMeasure (planeLabels z d) := ⟨by rw [plane_mass z hd]; exact ENNReal.ofReal_lt_top⟩
  have hi : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) := by
    constructor; rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hp : Measurable (fun u : E2 => (u,(1:ℝ))) := by fun_prop
  have hn : Measurable (fun u : E2 => (u,(0:ℝ))) := by fun_prop
  change (((planeLabels z d).map (fun u => (u,(1:ℝ))) +
    (planeLabels z d).map (fun u => (u,(0:ℝ)))) + interiorLabels z d) univ = _
  rw [add_apply,add_apply,Measure.map_apply hp MeasurableSet.univ,
    Measure.map_apply hn MeasurableSet.univ,preimage_univ,preimage_univ,
    show interiorLabels z d univ = planeLabels z d univ * volume.restrict (Ioo (0:ℝ) 1) univ by
      rw [interiorLabels,← univ_prod_univ,Measure.prod_prod],Measure.restrict_apply_univ,Real.volume_Ioo,
    sub_zero,ENNReal.ofReal_one,mul_one,plane_mass z hd,
    ← ENNReal.ofReal_add Real.pi_pos.le Real.pi_pos.le,
    ← ENNReal.ofReal_add (by positivity) Real.pi_pos.le]
  congr 1
  ring

/-- Finiteness of the measure on labels. -/
theorem label_finite (z : E2) (hd : 0 < d) : IsFiniteMeasure (diskLabels z d) :=
  ⟨by rw [label_mass z hd]; exact ENNReal.ofReal_lt_top⟩

variable {z : E2} {d M : ℝ} {c : E2 × ℝ → ℝ}

/-- Finiteness on one copy. -/
theorem plane_finite (z : E2) (hd : 0 < d) : IsFiniteMeasure (planeLabels z d) :=
  ⟨by rw [plane_mass z hd]; exact ENNReal.ofReal_lt_top⟩

/-- From fixed tilts to the three contributions. -/
theorem label_loss (hd : 0 < d) (hm : 0 ≤ M) (hc : Measurable c)
    (he : ∀ l ∈ Icc (0:ℝ) 1, planeLabels z d {u | c (u,l) ≠ 1} ≤ ENNReal.ofReal M) :
    MeasurableSet {p | c p ≠ 1} ∧ (diskLabels z d).real {p | c p ≠ 1} ≤ 3*M := by
  have hs : MeasurableSet {p | c p ≠ 1} := (measurableSet_eq_fun hc measurable_const).compl
  have hp : Measurable (fun u : E2 => (u,(1:ℝ))) := by fun_prop
  have hn : Measurable (fun u : E2 => (u,(0:ℝ))) := by fun_prop
  have := plane_finite z hd
  have hi : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) := by
    constructor; rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hi' : interiorLabels z d {p | c p ≠ 1} ≤ ENNReal.ofReal M := by
    rw [interiorLabels,Measure.prod_apply_symm hs]
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal M) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
      exact he _ (Ioo_subset_Icc_self hl)
    rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,
      ENNReal.ofReal_one,mul_one]
  refine ⟨hs,?_⟩
  rw [Measure.real]
  change ((((planeLabels z d).map (fun u => (u,(1:ℝ))) +
    (planeLabels z d).map (fun u => (u,(0:ℝ)))) + interiorLabels z d) {p | c p ≠ 1}).toReal ≤ _
  rw [add_apply,add_apply,Measure.map_apply hp hs,Measure.map_apply hn hs]
  have hb := add_le_add (add_le_add (he 1 ⟨zero_le_one,le_rfl⟩) (he 0 ⟨le_rfl,zero_le_one⟩)) hi'
  rw [← ENNReal.ofReal_add hm hm,← ENNReal.ofReal_add (add_nonneg hm hm) hm] at hb
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

end Flows.Billiards3D.Front.Guard
