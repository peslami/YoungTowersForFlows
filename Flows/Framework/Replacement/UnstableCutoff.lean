module

public import Flows.Framework.Replacement.RealizedUnfolding

/-! # Partition of unity at the unstable origins -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
namespace Realization
open Past Tower
variable (V : T.Realization)
open scoped ENNReal
noncomputable section
local notation "Z" => (X × (ℕ → ι)) × ℝ

/-- Smoothed unstable interval.
At fixed past and height, integrate the kernel over translations
that place the height in the preceding return interval. -/
def cutoff (χ : ℝ → ℝ) (y : ℕ → ι) (s : ℝ) : ℝ :=
  ∫ v, {v : ℝ | s-v ∈ Ico (-V.previousTime y) 0}.indicator χ v

/-- Partition of unity.
Only nonnegativity, measurability and unit integral of the
smoothing kernel enter this identity. -/
theorem cutoff_partition {χ : ℝ → ℝ} (hm : Measurable χ)
    (hp : ∀ v, 0 ≤ χ v) (hu : (∫ v, χ v) = 1) :
    ∀ᵐ z ∂V.towerMeasure, HasSum (fun i : ℤ =>
      V.cutoff χ (V.D.atOrigin i z).1.2 (V.unstableHeight (V.D.atOrigin i z))) 1 := by
  filter_upwards [V.unique_interval] with z hz
  let S (i : ℤ) := {v : ℝ | V.unstableHeight (V.D.atOrigin i z) - v ∈
    Ico (-V.previousTime (V.D.atOrigin i z).1.2) 0}
  have hs (i : ℤ) : MeasurableSet (S i) :=
    (measurable_const.sub measurable_id) measurableSet_Ico
  let f (i : ℤ) (v : ℝ) := ENNReal.ofReal ((S i).indicator χ v)
  have he (v : ℝ) : (∑' i : ℤ, f i v) = ENNReal.ofReal (χ v) := by
    obtain ⟨i,hi,hi'⟩ := hz v
    rw [tsum_eq_single i]
    · unfold f
      rw [indicator_of_mem (show v ∈ S i from hi)]
    intro j hj
    unfold f
    rw [indicator_of_notMem (show v ∉ S j from fun h => hj (hi' j h)),ENNReal.ofReal_zero]
  have hi : Integrable χ := by
    by_contra h
    rw [integral_undef h] at hu
    exact zero_ne_one hu
  have ht : (∑' i : ℤ, ∫⁻ v, f i v) = 1 := by
    rw [← lintegral_tsum (f := f) (fun i =>
      (hm.indicator (hs i)).ennreal_ofReal.aemeasurable)]
    simp_rw [he]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp),hu,ENNReal.ofReal_one]
  have hh := ENNReal.hasSum_toReal (ht.trans_ne ENNReal.one_ne_top)
  have hfin (i : ℤ) : (∫⁻ v, f i v) ≠ ⊤ :=
    ne_top_of_le_ne_top (ht.trans_ne ENNReal.one_ne_top) (le_tsum (fun j => ∫⁻ v, f j v) i)
  rw [← ENNReal.tsum_toReal_eq hfin,ht,ENNReal.toReal_one] at hh
  refine hh.congr_fun fun i => ?_
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (indicator_nonneg (fun v _ => hp v)))
    (hm.indicator (hs i)).aestronglyMeasurable)

end
end Realization
end YoungStructure
end Flows.Framework
