module

public import Flows.Framework.Plaques.LevelTranslation

/-! # Variation of the density and the observable along a level -/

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

/-- Variation before weighting.
The interior of a level is independent of the future. -/
theorem cut_future (h : V.UnstableRegular f K α) :
    ∀ᵐ y ∂V.E.m.snd, ∀ (i : ℕ) (x z : X),
      HeightBound (fun s => V.levelCut f i y x s - V.levelCut f i y z s)
        (K * dist x z ^ α) := by
  filter_upwards [h.estimates] with y hy
  intro i x z
  obtain ⟨hs,hl⟩ := V.interior_subset i y
  have he := (hy x z _ ordConnected_Ioo hs ⟨_,hl⟩).1
  have hk := (V.cut_bound h i y x).1
  refine cut_difference (V.level_slice h.measurable y x) (V.level_slice h.measurable y z)
    (fun _ => h.bound _) (fun _ => h.bound _)
    (by linarith [le_max_right (-V.previousTime y) (-(i:ℝ)-1)]) (by positivity) ?_
  rw [mul_pow,← double_exponent dist_nonneg]
  exact he

/-- Weighted variation. The density has exponent
at least that of the observable. The future diameter is at most one. -/
theorem level_future (h : V.UnstableRegular f K α) (ha : α ≤ T.ζ)
    (hl : ∀ x y, |V.E.H x y| ≤ L) {D : ℝ} (hd : 0 ≤ D)
    (he : ∀ x z y, |V.E.H x y - V.E.H z y| ≤ D * dist x z ^ T.ζ)
    (hc : 2*(L+D) ≤ A) :
    ∀ᵐ y ∂V.E.m.snd, ∀ (i : ℕ) (x z : X),
      HeightBound (fun s => V.levelValue f i y x s - V.levelValue f i y z s)
        (A*K * dist x z ^ α) := by
  filter_upwards [V.cut_future h] with y hy
  intro i x z
  have hm (p : X) : Measurable (V.levelCut f i y p) :=
    (V.level_slice h.measurable y p).indicator measurableSet_Ioo
  have hq : |V.E.H x y - V.E.H z y| ≤ D * dist x z ^ α :=
    (he x z y).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge_of_imp dist_nonneg (T.distortion.diameter x z)
        ha (fun _ hz => absurd hz T.distortion.exponent.ne')) hd)
  have hk := (V.cut_bound h i y z).1
  have hb := weighted_difference (hm x) (hm z) (hy i x z) (V.cut_bound h i y z)
    (hl x y) hq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hk)
      (Real.rpow_nonneg (dist_nonneg (x := x) (y := z)) α))
  apply hb.translated (a := (i:ℝ))
  filter_upwards [V.level_ae f i y x,V.level_ae f i y z] with s h₁ h₂
  rw [h₁,h₂]

end
end Realization
end YoungStructure
end Flows.Framework
