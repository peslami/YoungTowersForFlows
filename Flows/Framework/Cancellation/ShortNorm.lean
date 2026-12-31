module

public import Flows.Framework.Cancellation.EntryCancellation

/-! # Integrated height norm after cancellation -/

@[expose] public section
open MeasureTheory Set Function
namespace Flows.Framework.YoungStructure.Realization
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
variable {v : X → ℝ → ℝ} {γ C r : ℝ}

/-- Height norm after the change of origin.
At a fixed base point `p`, translation invariance of Lebesgue
measure removes the shift between stable and unstable heights. -/
theorem heightSize_atUnstable (v : X → ℝ → ℝ) (p : X × (ℕ → ι)) :
    heightSize (V.atUnstable v p) = heightSize (v p.1) := by
  unfold heightSize atUnstable
  rw [integral_sub_right_eq_self (fun s => v p.1 s ^ 2)]

/-- Integrated norm in unstable heights.
Project the joint measure to its future marginal `T.ν` and apply
Cauchy–Schwarz on this base of mass one. The height variable
is integrated against Lebesgue measure on the full line. -/
theorem atUnstable_size (hm : Measurable (uncurry v))
    (hi : Integrable (fun z => uncurry v z ^ 2) (T.ν.prod volume)) :
    Integrable (fun p => heightSize (V.atUnstable v p)) V.E.m ∧
      (∫ p, heightSize (V.atUnstable v p) ∂V.E.m) ≤ productHeight T.ν v := by
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  let f := fun x => heightSize (v x)
  have hf : Measurable f := measurable_heightSize hm
  have he : (fun x => f x ^ 2) = (fun x => ∫ s, v x s ^ 2) := by
    funext x
    exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hj : Integrable (fun x => f x ^ 2) T.ν := by rw [he]; exact hi.integral_prod_left
  have hu := ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hj).integrable
    (by norm_num)
  have hp : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  have hs := integral_map_of_stronglyMeasurable (μ := V.E.m) hp.measurable hf.stronglyMeasurable
  rw [hp.map_eq] at hs
  simp only [V.heightSize_atUnstable]
  refine ⟨hp.integrable_comp_of_integrable hu,hs.symm.le.trans ?_⟩
  have hb := height_mean_square T.mass f hj
  rw [he] at hb
  rw [productHeight,integral_prod _ hi]
  exact Real.le_sqrt_of_sq_le hb

/-- Integrated norm after stable transfer.
The transfer preserves square integrability. Use the actual norm
after `n` returns so that the cancellation gain is retained. -/
theorem transfer_size (hm : Measurable (uncurry v))
    (hi : Integrable (fun z => uncurry v z ^ 2) (T.ν.prod volume)) (n : ℕ) :
    let U := V.stableTransfer n v
    Integrable (fun p => heightSize (V.atUnstable U p)) V.E.m ∧
      (∫ p, heightSize (V.atUnstable U p) ∂V.E.m) ≤ productHeight T.ν U :=
  V.atUnstable_size (V.measurable_transfer hm n) (V.transfer_square hm hi n).1

/-- Integrated norm for an entry profile.
The entry height bound gives the initial square integrability
uniformly over the future. -/
theorem short_norm (hv : EntryEstimates T v γ C r) (n : ℕ) :
    let U := V.stableTransfer n v
    Integrable (fun p => heightSize (V.atUnstable U p)) V.E.m ∧
      (∫ p, heightSize (V.atUnstable U p) ∂V.E.m) ≤ productHeight T.ν U :=
  V.transfer_size hv.measurable (HeightBound.family_square T.mass hv.measurable hv.height).1 n

end
end Flows.Framework.YoungStructure.Realization
