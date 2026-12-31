module

public import Flows.Framework.Recovery.PastObservation

/-! # Integrating the partition in symbolic coordinates -/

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


/-- Joint integrability.
The height factor is integrable over past and height.
The density and the phase test cost uniform factors. -/
theorem integrable_pastKernel (hm : Measurable (uncurry F))
    (hi : Integrable (uncurry F) (V.E.m.snd.prod volume))
    (t : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ L) :
    Integrable (V.pastKernel F t g) ((V.E.m.snd.prod T.ν).prod (volume : Measure ℝ)) := by
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  obtain ⟨K,hk,he⟩ := V.density_absolute
  let U (z : ((ℕ → ι) × X) × ℝ) := F z.1.1 z.2
  have hu : Measurable U := hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hj : Integrable U ((V.E.m.snd.prod T.ν).prod (volume : Measure ℝ)) := by
    rw [integrable_prod_iff hu.aestronglyMeasurable]
    obtain ⟨ha,hc⟩ := (integrable_prod_iff hi.aestronglyMeasurable).mp hi
    exact ⟨Measure.quasiMeasurePreserving_fst.ae ha,hc.comp_fst T.ν⟩
  refine ((hj.abs.const_mul K).mul_const |L|).mono'
    (V.measurable_pastKernel hm t hg).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,pastKernel,abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (he _ _) (abs_nonneg _))
    ((hb _).trans (le_abs_self _)) (abs_nonneg _) (mul_nonneg hk.le (abs_nonneg _))

/-- Joint integral formula.
Integrate first in height and next in the future, leaving
the symbolic past as the outer variable. -/
theorem integral_pastKernel (t : ℝ) (g : M → ℝ) (hi : Integrable (V.pastKernel F t g) ((V.E.m.snd.prod T.ν).prod (volume : Measure ℝ))) :
    (∫ z, V.pastKernel F t g z ∂((V.E.m.snd.prod T.ν).prod (volume : Measure ℝ))) = V.pastObservation F t g := by
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  rw [integral_prod _ hi,integral_prod _ hi.integral_prod_left]
  rfl

/-- Shell identity.
The shell series represents the observation before localization.
The equality holds for every signed time. -/
theorem past_partition (hm : Measurable (uncurry F))
    (hi : Integrable (uncurry F) (V.E.m.snd.prod volume)) (hr : 0 ≤ R)
    (t : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ L) :
    HasSum (fun i => V.pastObservation (fun y => HeightPartition.piece R i * F y) t g)
      (V.pastObservation F t g) := by
  have hj := V.integrable_pastKernel hm hi t hg hb
  rw [← V.integral_pastKernel t g hj]
  refine (HeightPartition.integral_pieces hr hj measurable_snd).congr_fun fun i => ?_
  let G (y : ℕ → ι) := HeightPartition.piece R i * F y
  have he : (fun z => HeightPartition.piece R i z.2 * V.pastKernel F t g z) =
      V.pastKernel G t g := by
    funext z
    simp only [pastKernel,G,Pi.mul_apply]
    ring
  have hG : Measurable (uncurry G) :=
    ((HeightPartition.smooth R i).continuous.measurable.comp measurable_snd).mul hm
  have hiG : Integrable (uncurry G) (V.E.m.snd.prod volume) := by
    refine hi.mono hG.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    obtain ⟨hl,hu⟩ := HeightPartition.range_piece hr i z.2
    simp only [uncurry,G,Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg hl]
    exact mul_le_of_le_one_left (abs_nonneg _) hu
  rw [he]
  exact (V.integral_pastKernel t g (V.integrable_pastKernel hG hiG t hg hb)).symm

end
end Flows.Framework.YoungStructure.Realization
