module

public import Flows.Anosov.Records.RecordsRead

/-! # Bounds for the two coordinates -/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal Function
noncomputable section
namespace Flows.Anosov.Records.Stopping
variable {X I : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    (P : Stopping ν I) {E F : Set X} {G : Set ℝ}

/-- Single piece.
Bound the coefficient by the normalized mass of the piece. -/
theorem one_mass (i : I) (he : MeasurableSet E) :
    P.weight i * P.arc i E ≤ ν (P.piece i ∩ E) * (ν P.Y)⁻¹ := by
  rw [weight,arc,smul_apply,smul_eq_mul,Measure.restrict_apply he,inter_comm E]
  calc
    _ = (ν (P.piece i ∩ P.Y) * (ν (P.piece i))⁻¹) *
        (ν (P.piece i ∩ E) * (ν P.Y)⁻¹) := by ac_rfl
    _ ≤ 1 * (ν (P.piece i ∩ E) * (ν P.Y)⁻¹) := by
      apply mul_le_mul_of_nonneg_right _ bot_le
      exact (mul_le_mul_of_nonneg_right (measure_mono inter_subset_left) bot_le).trans_eq
        (ENNReal.mul_inv_cancel (P.positive i).ne' (measure_ne_top _ _))
    _ = _ := one_mul _

/-- Marginal estimate.
Sum over disjoint pieces and retain the starting normalization. -/
theorem marginal_le [Countable I] (M : ℝ) (he : MeasurableSet E) (hg : MeasurableSet G)
    (hp : ∀ i, P.piece i ⊆ F) :
    P.triples M (E ×ˢ univ ×ˢ G) ≤ ν (F ∩ E) * (ν P.Y)⁻¹ := by
  rw [P.read M he MeasurableSet.univ hg]
  split_ifs
  · simp only [P.arc_mass,mul_one]
    have hd : Pairwise (AEDisjoint ν on fun i => P.piece i ∩ E) :=
      fun _ _ hij => measure_mono_null (inter_subset_inter inter_subset_left inter_subset_left)
        (P.disjoint hij)
    refine (tsum_le_tsum (fun i => P.one_mass i he)).trans ?_
    rw [ENNReal.tsum_mul_right,← measure_iUnion₀ hd
      (fun i => ((P.sets i).inter he).nullMeasurableSet)]
    exact mul_le_mul_of_nonneg_right (measure_mono (iUnion_subset fun i =>
      inter_subset_inter (hp i) Subset.rfl)) bot_le
  exact bot_le

end Flows.Anosov.Records.Stopping
