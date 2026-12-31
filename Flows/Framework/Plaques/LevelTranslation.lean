module

public import Flows.Framework.Plaques.LevelFamily

/-! # Translation regularity of delayed profiles -/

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
open NaturalExtension
variable {f : M → ℝ} {K α L A : ℝ}

/-- Translation before weighting. Use the overlap
estimate with the negative of the translation parameter. -/
theorem cut_translate (h : V.UnstableRegular f K α) (ha : α ≤ 1/2) :
    ∀ᵐ y ∂V.E.m.snd, ∀ (i : ℕ) (x : X) (v : ℝ), |v| ≤ 1 →
      HeightBound (fun s => V.levelCut f i y x s - V.levelCut f i y x (s-v))
        (3*K * |v| ^ α) := by
  filter_upwards [h.estimates] with y hy
  intro i x v hv
  obtain ⟨hs,hl⟩ := V.interior_subset i y
  have he := (hy x x _ ordConnected_Ioo hs ⟨_,hl⟩).2 (-v) (by simpa using hv)
  apply cut_translation (V.level_slice h.measurable y x) (fun _ => h.bound _) hv ha
  simpa only [interiorLevel,← sub_eq_add_neg,abs_neg,sq_abs,sub_sq_comm] using he

/-- Weighted translation. Outside a null set of
pasts, every level satisfies the height estimate for all translations. -/
theorem level_translate (h : V.UnstableRegular f K α) (ha : α ≤ 1/2)
    (hl : ∀ x y, |V.E.H x y| ≤ L) (hc : 3*L ≤ A) :
    ∀ᵐ y ∂V.E.m.snd, ∀ (i : ℕ) (x : X) (v : ℝ), |v| ≤ 1 →
      HeightBound (fun s => V.levelValue f i y x s - V.levelValue f i y x (s-v))
        (A*K * |v| ^ α) := by
  filter_upwards [V.cut_translate h ha] with y hy
  intro i x v hv
  have hh := hy i x v hv
  have hb : |V.E.H x y| * (3*K * |v| ^ α) ≤ A*K * |v| ^ α := by
    have hk := (V.cut_bound h i y x).1
    refine (mul_le_mul_of_nonneg_right (hl x y) hh.1).trans ?_
    linarith [mul_le_mul_of_nonneg_right hc
      (mul_nonneg hk (Real.rpow_nonneg (abs_nonneg v) α))]
  apply (hh.scale hb).translated (a := (i:ℝ))
  have he := V.level_ae f i y x
  filter_upwards [he,(measurePreserving_sub_right volume v).quasiMeasurePreserving.ae he]
    with s hs ht
  rw [hs,ht,sub_right_comm s v (i:ℝ),mul_sub]

end
end Realization
end YoungStructure
end Flows.Framework
