module

public import Flows.Anosov.Visits.VisitsArc

/-! # Passing from short arcs to finite covers -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Transverse
variable {M : Type} [MeasurableSpace M] {ν : Measure ℝ} [IsFiniteMeasure ν]
    {f : M → ℝ≥0∞} {γ : ℝ → M} {Q : Set ℝ}

/-- Unnormalized arc integral.
Restore the mass of the label interval. -/
theorem arc_unnormalize (hQ : ν Q ≠ 0) (hg : AEMeasurable γ (ν.restrict Q))
    (hf : Measurable f) :
    ν Q * (∫⁻ x, f x ∂arcMeasure ν Q γ) = ∫⁻ u in Q, f (γ u) ∂ν := by
  rw [arcMeasure,lintegral_smul_measure,smul_eq_mul,lintegral_map' hf.aemeasurable hg,
    ← mul_assoc,ENNReal.mul_inv_cancel hQ (measure_ne_top _ _),one_mul]

/-- Estimate on a covered arc.
Control the normalized integral using a finite cover without disjointness. -/
theorem arc_cover_bound {ι : Type} [Fintype ι] {s : ι → Set ℝ}
    (hs : Q ⊆ ⋃ i, s i) {k u : ℝ} (hk : 0 < k) (hq : k ≤ ν.real Q)
    (hg : AEMeasurable γ (ν.restrict Q)) (hf : Measurable f)
    (hm : ∀ i, ν (s i) ≠ 0 ∧ AEMeasurable γ (ν.restrict (s i)))
    (hb : ∀ i, (∫⁻ x, f x ∂arcMeasure ν (s i) γ) ≤ ENNReal.ofReal u) :
    (∫⁻ x, f x ∂arcMeasure ν Q γ) ≤
      ENNReal.ofReal (k⁻¹ * (((Fintype.card ι : ℝ) * ν.real univ + 1) * u)) := by
  have hQ : ENNReal.ofReal k ≤ ν Q := (ENNReal.ofReal_le_ofReal hq).trans_eq
    (ofReal_measureReal (measure_ne_top _ _))
  have hQ' := ((ENNReal.ofReal_pos.mpr hk).trans_le hQ).ne'
  refine remove_mass hk (by positivity) hQ ?_ (le_refl u)
  rw [arc_unnormalize hQ' hg hf]
  refine (lintegral_mono_set hs).trans ((lintegral_iUnion_le s (fun x => f (γ x))).trans ?_)
  rw [tsum_fintype]
  have hb' (i : ι) : (∫⁻ x in s i, f (γ x) ∂ν) ≤ ν univ * ENNReal.ofReal u := by
    rw [← arc_unnormalize (hm i).1 (hm i).2 hf]
    exact mul_le_mul' (measure_mono (subset_univ _)) (hb i)
  refine (Finset.sum_le_sum (fun i _ => hb' i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_left
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ofReal_measureReal]

end Flows.Anosov.Visits
