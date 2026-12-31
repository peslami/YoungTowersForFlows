module

public import Flows.Framework.Replacement.ArrivalDensity
public import Flows.Framework.Replacement.FinalTest

/-! # Pairing the delayed profile with a stable test

First keep the future and height fixed and integrate the arrival
density over the past. On returning to the tower each term in
the periodized product uses the same translated input. -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace Flows.Framework.YoungStructure.Realization
open Tower
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
local notation "Z" => (X × (ℕ → ι)) × ℝ
variable {χ : ℝ → ℝ} {v k : X → ℝ → ℝ} {K R L D B : ℝ}

/-- Reduction at every origin.
The tower point in the half-open region is the unique
representative of all its integer changes of origin. -/
theorem reduce_atOrigin :
    ∀ᵐ z ∂V.towerMeasure, ∀ i : ℤ, V.D.reduce (V.D.atOrigin i z) = z := by
  let _ : IsFiniteMeasure V.E.m :=
    ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  rw [towerMeasure,← lift_congr V.roof_eq]
  apply Measure.smul_absolutelyContinuous.ae_le
  filter_upwards [ae_restrict_mem (measurable_region V.D.measurable)] with z hz
  intro i
  obtain ⟨j,hj⟩ := V.reduce_origin (V.D.atOrigin i z)
  rw [hj,← V.D.origin_add]
  have hu := V.D.reduce_mem (V.D.atOrigin i z)
  rw [hj,← V.D.origin_add] at hu
  have h₀ : V.D.atOrigin 0 z ∈ region V.D.r := by simpa [Suspension.atOrigin] using hz
  rw [(V.D.unique_origin z).unique hu h₀]
  simp [Suspension.atOrigin]

/-- Arrival identity at all origins.
Transport the full set for the arrival identity by all
integer changes of origin on the unrestricted height axis. -/
theorem arrival_atOrigin (hχ : Smoothing χ K) (hR : ∀ x y, |T.B.shift x y| ≤ R)
    (hs : ∀ x s, v x s ≠ 0 → |s| ≤ L) (hd : L+R+2 ≤ D) :
    ∀ᵐ z ∂V.towerMeasure, ∀ i : ℤ, let p := V.D.atOrigin i z
      (∫ x, T.B.timeS x ∂T.ν) * V.arrival χ v D p.1 p.2 =
        V.cutoff χ p.1.2 (V.unstableHeight p) * V.towerInput v (V.D.flow.act (-D) z) := by
  let _ : IsFiniteMeasure V.E.m :=
    ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have ha := V.arrival_eq hχ hR hs hd
  have hq (i : ℤ) := (V.D.origin_preserves V.preserves i).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst.ae ha)
  filter_upwards [V.reduce_atOrigin,Measure.smul_absolutelyContinuous.ae_le
    (ae_restrict_of_ae (ae_all_iff.mpr hq))] with z hz h
  intro i p
  have he := h i p.2
  rw [Prod.mk.eta,hz i] at he
  exact he

/-- Periodized product.
The input translated by the negative delay factors out of
the entire series, leaving the final test. -/
theorem arrival_periodize (hχ : Smoothing χ K) (hR : ∀ x y, |T.B.shift x y| ≤ R)
    (hs : ∀ x s, v x s ≠ 0 → |s| ≤ L) (hd : L+R+2 ≤ D) (k : X → ℝ → ℝ) :
    ∀ᵐ z ∂V.towerMeasure, (∫ x, T.B.timeS x ∂T.ν) * V.periodize
      (fun p => V.arrival χ v D p.1 p.2 * k p.1.1 p.2) z =
      V.towerInput v (V.D.flow.act (-D) z) * V.finalTest χ k z := by
  filter_upwards [V.arrival_atOrigin hχ hR hs hd] with z hz
  unfold finalTest periodize
  rw [← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [← mul_assoc,hz i]
  ring

/-- Pairing after averaging the past.
The test has the same value throughout each past section,
so it may be moved into the conditional integral. -/
theorem stable_test_pairing {U : X × (ℕ → ι) → ℝ → ℝ}
    (hi : Integrable (fun p : Z => U p.1 p.2 * k p.1.1 p.2) (V.E.m.prod volume)) :
    (∫ p, V.stableMean U p.1 p.2 * k p.1 p.2 ∂T.ν.prod volume) =
      ∫ p, U p.1 p.2 * k p.1.1 p.2 ∂V.E.m.prod volume := by
  refine Eq.trans ?_ (V.integral_stableMean (U := fun p s => U p s * k p.1 s) hi).2.2
  apply integral_congr_ae
  exact ae_of_all _ fun p => by simp only [uncurry,stableMean,integral_mul_const]

/-- Exact pairing at a fixed delay.
Unfolding cancels the mean roof in the translated input.
Invariance then transfers the delay to the final test. -/
theorem delay_pairing (hχ : Smoothing χ K) (hR : ∀ x y, |T.B.shift x y| ≤ R)
    (hs : ∀ x s, v x s ≠ 0 → |s| ≤ L) (hd : L+R+2 ≤ D)
    (hv : Measurable (uncurry v))
    (hi : Integrable (uncurry (V.arrival χ v D)) (V.E.m.prod volume))
    (hk : Measurable (uncurry k)) (hb : ∀ x s, |k x s| ≤ B) :
    (∫ p, V.delayedProfile χ v D p.1 p.2 * k p.1 p.2 ∂T.ν.prod volume) =
      ∫ z, V.towerInput v z * V.finalTest χ k (V.D.flow.act D z) ∂V.towerMeasure := by
  let F : Z → ℝ := fun p => V.arrival χ v D p.1 p.2 * k p.1.1 p.2
  let m := ∫ x, T.B.timeS x ∂T.ν
  have hg : Measurable (fun p : Z => k p.1.1 p.2) :=
    hk.comp (measurable_fst.fst.prodMk measurable_snd)
  have hm : Measurable F := (V.measurable_arrival hχ hv D).mul hg
  have hj : Integrable F (V.E.m.prod volume) := hi.mul_bdd hg.aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_eq_abs _).le.trans (hb _ _))
  have hu : Integrable (fun z => m * V.periodize F z) V.towerMeasure :=
    (V.integrable_periodize hm hj).const_mul _
  have ht := V.tower_preserves D
  have he := integral_map ht.measurable.aemeasurable
    (hu.aestronglyMeasurable.mono_measure ht.map_eq.le)
  rw [ht.map_eq] at he
  rw [delayedProfile,V.stable_test_pairing hj]
  calc
    _ = m * ∫ z, V.periodize F z ∂V.towerMeasure := by
      rw [V.signed_unfolding hm hj,← mul_assoc]
      unfold m
      rw [mul_inv_cancel₀ V.input_mean_pos.ne',one_mul]
    _ = ∫ z, V.towerInput v z * V.finalTest χ k (V.D.flow.act D z) ∂V.towerMeasure := by
      rw [← integral_const_mul,he]
      apply integral_congr_ae
      filter_upwards [ht.quasiMeasurePreserving.ae (V.arrival_periodize hχ hR hs hd k)]
        with z hz
      rw [← V.D.flow.add,neg_add_cancel,V.D.flow.zero] at hz
      exact hz

end Flows.Framework.YoungStructure.Realization
end
