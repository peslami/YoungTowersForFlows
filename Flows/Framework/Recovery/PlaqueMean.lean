module

public import Flows.Framework.Recovery.HeightMean

/-! # Means over the unstable plaque at a fixed symbolic past -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}

/-- Measure on an unstable plaque.
At fixed past the joint density weights the future marginal. -/
def plaqueMeasure (y : ℕ → ι) := T.ν.withDensity (fun x => ENNReal.ofReal (V.E.H x y))

/-- Normalization on every plaque.
Use the future integral of the joint density. -/
theorem plaque_mass (y : ℕ → ι) : V.plaqueMeasure y univ = 1 := by
  rw [plaqueMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact V.E.future_integral y

/-- Plaque mean.
Keep the past and height fixed while integrating in the future coordinate. -/
def plaqueMean (U : X × (ℕ → ι) → ℝ → ℝ) (y : ℕ → ι) (s : ℝ) :=
  ∫ x, U (x,y) s ∂V.plaqueMeasure y

/-- Density formula.
The formula in the original future measure makes the dependence
on the past explicit. -/
theorem plaque_formula (U : X × (ℕ → ι) → ℝ → ℝ) (y : ℕ → ι) (s : ℝ) :
    V.plaqueMean U y s = ∫ x, V.E.H x y * U (x,y) s ∂T.ν := by
  have hm : Measurable fun x => ENNReal.ofReal (V.E.H x y) :=
    (V.E.measurable.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  obtain ⟨D,hD,hd⟩ := V.E.bounds
  have hp (x) : 0 ≤ V.E.H x y := (inv_pos.mpr hD).le.trans (hd x y).1
  rw [plaqueMean,plaqueMeasure,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]

/-- Joint measurability of the mean.
Integrate the measurable density times the profile. -/
theorem measurable_mean (hm : Measurable (uncurry U)) :
    Measurable (uncurry (V.plaqueMean U)) := by
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  have he : Measurable (fun p : ((ℕ → ι) × ℝ) × X =>
      V.E.H p.2 p.1.1 * U (p.2,p.1.1) p.1.2) :=
    (V.E.measurable.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
      (hm.comp ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)))
  change Measurable (fun p : (ℕ → ι) × ℝ => V.plaqueMean U p.1 p.2)
  simp only [plaque_formula]
  exact he.stronglyMeasurable.integral_prod_right'.measurable

/-- Plaque bound.
The displacement is constant over the plaque. -/
theorem mean_weight (hm : Measurable (uncurry U)) (y : ℕ → ι)
    (hw : ∀ x, WeightedHeight (U (x,y)) a R K) :
    WeightedHeight (V.plaqueMean U y) a R K :=
  WeightedHeight.mean (F := fun x => U (x,y)) (V.plaque_mass y)
    (hm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)) hw

/-- Error on a plaque.
The common weighted bound gives integrability on the product of
the plaque measure and Lebesgue measure. Use the difference
estimate with the first future coordinate fixed. -/
theorem mean_error (ha : 0 < a) (hm : Measurable (uncurry U)) (y : ℕ → ι)
    (hw : ∀ x, WeightedHeight (U (x,y)) a R K) (x : X)
    (he : ∀ z, WeightedHeight (fun s => U (x,y) s - U (z,y) s) a R L) :
    WeightedHeight (fun s => U (x,y) s - V.plaqueMean U y s) a R L := by
  obtain ⟨_,_,hc⟩ := WeightedHeight.family ha
  have hf : Measurable (uncurry (fun z => U (z,y))) :=
    hm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hi := (hc (V.plaque_mass y) (fun z => U (z,y)) (fun _ => R) K hf
    (Eventually.of_forall hw)).1
  exact WeightedHeight.deviation (V.plaque_mass y) hf hi
    (hm.comp (measurable_const.prodMk measurable_id)) he

end
end Flows.Framework.YoungStructure.Realization
