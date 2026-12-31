module

public import Flows.Anosov.Records.RecordsTogether
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Summation over stopping pieces -/

@[expose] public section
open MeasureTheory Set Real Filter
open scoped ENNReal Function
noncomputable section
namespace Flows.Anosov.Records.Stopping
variable {X I : Type} [MeasurableSpace X] {ν : Measure X}
    (P : Stopping ν I) [Countable I]

/-- Integral over the chosen subset.
Use the partition and a constant value on each piece. -/
theorem partition_sum {f : X → ℝ} {a : I → ℝ} (hi : IntegrableOn f P.Y ν)
    (he : ∀ i, ∀ᵐ x ∂ν.restrict (P.piece i ∩ P.Y), f x = a i) :
    HasSum (fun i => (P.weight i).toReal * a i)
      ((∫ x in P.Y, f x ∂ν) / ν.real P.Y) := by
  let D (i : I) := P.piece i ∩ P.Y
  have hd : Pairwise (AEDisjoint ν on D) := fun _ _ hij =>
    measure_mono_null (inter_subset_inter inter_subset_left inter_subset_left) (P.disjoint hij)
  have h : (⋃ i, D i) =ᵐ[ν] P.Y := by
    filter_upwards [P.cover] with x hx
    rw [mem_iUnion]
    exact ⟨fun ⟨_,hi'⟩ => hi'.2,fun hy =>
      (hx hy).elim fun i hi' => ⟨i,hi',hy⟩⟩
  have hh := hasSum_integral_iUnion_ae (fun i =>
    ((P.sets i).inter P.measurable).nullMeasurableSet) hd ((integrableOn_congr_set_ae h).mpr hi)
  rw [setIntegral_congr_set h] at hh
  rw [div_eq_mul_inv]
  convert hh.mul_right (ν.real P.Y)⁻¹ using 1
  funext i
  have h' : f =ᵐ[ν.restrict (P.piece i ∩ P.Y)] fun _ => a i := he i
  rw [integral_congr_ae h',setIntegral_const,smul_eq_mul,weight,ENNReal.toReal_mul,
    ENNReal.toReal_inv,measureReal_def,measureReal_def]
  ring

end Flows.Anosov.Records.Stopping
