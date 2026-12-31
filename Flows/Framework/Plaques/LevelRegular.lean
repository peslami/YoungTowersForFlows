module

public import Flows.Framework.Plaques.LevelFuture

/-! # Uniform regularity of the delayed density profiles -/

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

/-- Regular profiles. Choose the constant from
the joint density bounds before fixing the observable. For almost
every past the estimates apply simultaneously at all delays. -/
theorem regular_levels :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α ≤ T.ζ/2 →
      ∀ (f : M → ℝ) (K : ℝ) (hk : 0 < K) (h : V.UnstableRegular f K α),
        ∀ᵐ y ∂V.E.m.snd, ∀ i : ℕ, ((V.levelFamily h hk).profile (i,y)).Regular (C*K) α 2 := by
  obtain ⟨L,hL,hl⟩ := V.E.bounds
  obtain ⟨D,hD,hd⟩ := V.E.holder
  have hb (x y) : |V.E.H x y| ≤ L := by
    rw [abs_of_pos ((inv_pos.mpr hL).trans_le (hl x y).1)]
    exact (hl x y).2
  let C := 3*L + 2*D
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,fun α ha ha' f K hk h => ?_⟩
  have h₁ := V.level_translate h (by linarith [T.exponent]) hb
    (show 3*L ≤ C by unfold C; linarith)
  have h₂ := V.level_future h (by linarith) hb hD hd
    (show 2*(L+D) ≤ C by unfold C; linarith)
  filter_upwards [h₁,h₂] with y ht hf
  intro i
  refine ⟨mul_pos hc hk,⟨ha,by linarith [T.exponent]⟩,by norm_num,
    V.level_support f i y,fun x => V.level_bound h i y x ?_,ht i,hf i⟩
  exact mul_le_mul_of_nonneg_right ((hb x y).trans (by unfold C; linarith)) hk.le

end
end Realization
end YoungStructure
end Flows.Framework
