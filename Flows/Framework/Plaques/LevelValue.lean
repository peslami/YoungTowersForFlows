module

public import Flows.Framework.Plaques.HeightLevels

/-! # The density on each delayed unstable plaque -/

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
variable {f g : M → ℝ}

/-- Density on a level.
The label records the integer delay and the symbolic past. -/
def levelValue (f : M → ℝ) (i : ℕ) (y : ℕ → ι) (x : X) : ℝ → ℝ :=
  (levelWindow (V.previousTime y) i).indicator fun s =>
    V.E.H x y * f (ψ.act (s-i) (T.u (x,V.π y)))

/-- Joint measurability.
The truncation depends on the delay, past and translated height. -/
theorem measurable_levelValue (hf : Measurable f) :
    Measurable fun p : ((ℕ × (ℕ → ι)) × X) × ℝ =>
      V.levelValue f p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  let B := ((ℕ × (ℕ → ι)) × X) × ℝ
  have hi : Measurable (fun p : B => (p.1.1.1 : ℝ)) :=
    (measurable_of_countable (fun i : ℕ => (i : ℝ))).comp
      (measurable_fst.comp (measurable_fst.comp measurable_fst))
  have hy : Measurable (fun p : B => p.1.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hx : Measurable (fun p : B => p.1.2) := measurable_snd.comp measurable_fst
  have hs : MeasurableSet {p : B | p.2 ∈ levelWindow (V.previousTime p.1.1.2) p.1.1.1} :=
    (measurableSet_le (measurable_const.max (hi.sub (V.measurable_previousTime.comp hy)))
      measurable_snd).inter (measurableSet_lt measurable_snd measurable_const)
  have hm : Measurable (fun p : B => V.E.H p.1.2 p.1.1.2 *
      f (ψ.act (p.2-p.1.1.1) (T.u (p.1.2,V.π p.1.1.2)))) :=
    (V.E.measurable.comp (hx.prodMk hy)).mul (hf.comp (ψ.measurable.comp
      ((measurable_snd.sub hi).prodMk (T.unstable_origin.comp
        (hx.prodMk (V.measurable.comp hy))))))
  exact hm.indicator hs

/-- Sum at a fixed future and past.
Translation by the delay changes the observation time from t to t-i. -/
theorem sum_levels (x : X) (y : ℕ → ι) (t : ℝ)
    (h : IntegrableOn (fun v => f (ψ.act v (T.u (x,V.π y))) *
      g (ψ.act (t+v) (T.u (x,V.π y)))) (Ico (-V.previousTime y) 0)) :
    HasSum (fun i : ℕ => ∫ s, V.levelValue f i y x s *
      g (ψ.act (t-i+s) (T.u (x,V.π y))))
      (V.E.H x y * ∫ v in Ico (-V.previousTime y) 0,
        f (ψ.act v (T.u (x,V.π y))) * g (ψ.act (t+v) (T.u (x,V.π y)))) := by
  refine ((level_sum h).mul_left (V.E.H x y)).congr_fun fun i => ?_
  rw [← integral_const_mul,← integral_indicator
    (show MeasurableSet (levelWindow (V.previousTime y) i) from measurableSet_Ico)]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  by_cases hs : s ∈ levelWindow (V.previousTime y) i
  · simp only [levelValue,indicator_of_mem hs,mul_assoc,show t-i+s = t+(s-i) by ring]
  simp [levelValue,hs]

end
end Realization
end YoungStructure
end Flows.Framework
