module

public import Flows.Framework.Cancellation.SquareShifts

/-! # Transfer of a height increment between two profiles -/

@[expose] public section
open MeasureTheory Function Set
namespace Flows.Framework.YoungStructure.Realization
noncomputable section
variable {f g : ℝ → ℝ} {K t : ℝ}

/-- Comparison at two heights.
Compare the two values `x,y` of the first profile with the values
`u,v` of the second profile at the same heights. -/
theorem shift_gap_sq (x y u v : ℝ) :
    (x-y)^2 ≤ 2*(u-v)^2 + 4*((x-u)^2 + (y-v)^2) := by
  nlinarith [sq_nonneg ((x-u) - (y-v) - (u-v)),sq_nonneg ((x-u) + (y-v))]

/-- Transfer of one height increment.
The two squared gaps have the same integral over the height line
by invariance under translation by the increment `t`. -/
theorem shiftEnergy_transfer (hf : HeightBound f K) (hg : HeightBound g K)
    (hm : Measurable f) (hn : Measurable g) (t : ℝ) :
    shiftEnergy f t ≤ 2 * shiftEnergy g t + 8 * (∫ s, (f s - g s)^2) := by
  have hi := (hg.energy hn t).2.1
  have hj := (hf.difference hg hm hn).2.1
  have hk := hj.comp_add_right t
  have hl : Integrable (fun s => (f s - g s)^2 + (f (s+t) - g (s+t))^2) := hj.add hk
  have hu := integral_mono (hf.energy hm t).2.1
    ((hi.const_mul 2).add (hl.const_mul 4))
    (fun s => shift_gap_sq (f s) (f (s+t)) (g s) (g (s+t)))
  simp only [Pi.add_apply] at hu
  rw [integral_add (hi.const_mul 2) (hl.const_mul 4),integral_const_mul,
    integral_const_mul,integral_add hj hk,
    integral_add_right_eq_self (fun s => (f s - g s)^2) t] at hu
  unfold shiftEnergy
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω} {S : Set Ω}
    {F G : Ω → ℝ → ℝ}

/-- Transfer on a restricted set.
Integrate the gap over the full measure `π₀`. Only the energy of the
second profile `G` on the set `S` enters the estimate. -/
theorem restricted_shift_transfer (hm : Measurable (uncurry F)) (hn : Measurable (uncurry G))
    (hf : ∀ z, HeightBound (F z) K) (hg : ∀ z, HeightBound (G z) K)
    (hb : Integrable (fun z => ∫ s, (F z s - G z s)^2) π₀)
    (hd : Integrable (fun z => shiftEnergy (G z) t) (π₀.restrict S)) :
    Integrable (fun z => shiftEnergy (F z) t) (π₀.restrict S) ∧
      Real.sqrt (∫ z in S, shiftEnergy (F z) t ∂π₀) ≤
        2*(2*Real.sqrt (∫ z, ∫ s, (F z s - G z s)^2 ∂volume ∂π₀) +
          Real.sqrt (∫ z in S, shiftEnergy (G z) t ∂π₀)) := by
  refine restricted_cost (K := 2) (measurable_shiftEnergy hm measurable_const)
    (fun _ => shiftEnergy_nonneg _ _) hb (fun _ => integral_nonneg fun _ => sq_nonneg _)
    hd (fun _ => shiftEnergy_nonneg _ _) (by norm_num) ?_
  refine Filter.Eventually.of_forall fun z => ?_
  have hu : Measurable (F z) := hm.comp (measurable_const.prodMk measurable_id)
  have hv : Measurable (G z) := hn.comp (measurable_const.prodMk measurable_id)
  rw [add_comm,show (2:ℝ)*2^2 = 8 by norm_num]
  exact shiftEnergy_transfer (hf z) (hg z) hu hv t

/-- Transfer with the product height norm.
Integrate first over height and then over the full base measure `π₀`
to express the cost of the gap in the norm on the product. -/
theorem product_shift_transfer [SFinite π₀] (hm : Measurable (uncurry F))
    (hn : Measurable (uncurry G)) (hf : ∀ z, HeightBound (F z) K)
    (hg : ∀ z, HeightBound (G z) K)
    (hb : Integrable (fun z => uncurry (F-G) z ^ 2) (π₀.prod volume))
    (hd : Integrable (fun z => shiftEnergy (G z) t) (π₀.restrict S)) :
    Integrable (fun z => shiftEnergy (F z) t) (π₀.restrict S) ∧
      Real.sqrt (∫ z in S, shiftEnergy (F z) t ∂π₀) ≤
        2*(2*productHeight π₀ (F-G) + Real.sqrt (∫ z in S, shiftEnergy (G z) t ∂π₀)) := by
  rw [productHeight,integral_prod _ hb]
  exact restricted_shift_transfer hm hn hf hg hb.integral_prod_left hd

end
end Flows.Framework.YoungStructure.Realization
