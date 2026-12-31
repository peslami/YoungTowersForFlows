module

public import Flows.Framework.Recovery.MeanSize

/-! # Integrated size of the initial plaque mean -/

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

/-- Integrating sizes on a plaque.
Averaging the height norms over the plaque gives an
integrable function of the past by the joint density formula. -/
theorem plaque_size_integrable (hm : Measurable (uncurry U))
    (hb : ∀ p, HeightBound (U p) K) :
    Integrable (fun y => ∫ x, heightSize (U (x,y)) ∂V.plaqueMeasure y) V.E.m.snd := by
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have hi := integrable_heightSize (μ := V.E.m) hm hb
  rw [V.E.joint] at hi
  have hd : Measurable fun p : X × (ℕ → ι) => ENNReal.ofReal (V.E.H p.1 p.2) :=
    V.E.measurable.ennreal_ofReal
  have hj := (integrable_withDensity_iff_integrable_smul' hd
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi
  obtain ⟨D,hD,hl⟩ := V.E.bounds
  have hp (x y) : 0 ≤ V.E.H x y := (inv_pos.mpr hD).le.trans (hl x y).1
  apply hj.integral_prod_right.congr
  refine Eventually.of_forall fun y => ?_
  simp only [ENNReal.toReal_ofReal (hp _ _),smul_eq_mul]
  exact (V.plaque_formula (fun p _ => heightSize (U p)) y 0).symm

/-- Integrated contraction.
Apply the triangle inequality in height at each past and then
recover the joint integral using the plaque density. -/
theorem plaque_size (hm : Measurable (uncurry U)) (hb : ∀ p, HeightBound (U p) K) :
    (∫ y, heightSize (V.plaqueMean U y) ∂V.E.m.snd) ≤ ∫ p, heightSize (U p) ∂V.E.m := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  have hf (y : ℕ → ι) : Measurable (uncurry (fun x => U (x,y))) :=
    hm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hi := integrable_heightSize (μ := V.E.m.snd) (V.measurable_mean hm)
    (fun y => HeightBound.mean (V.plaque_mass y) (hf y) (fun x => hb (x,y)))
  refine (integral_mono hi (V.plaque_size_integrable hm hb)
    (fun y => heightSize_mean (V.plaque_mass y) (hf y) (fun x => hb (x,y)))).trans_eq ?_
  rw [V.integrate_joint (integrable_heightSize hm hb)]
  exact integral_congr_ae (Eventually.of_forall fun y =>
    V.plaque_formula (fun p _ => heightSize (U p)) y 0)

/-- Integrated invariance.
The translation disappears from the height norm and the iterated
inverse map preserves the joint measure. -/
theorem transported_size (hm : Measurable (uncurry U)) (n : ℕ) :
    (∫ p, heightSize (V.transported U n p) ∂V.E.m) = ∫ p, heightSize (U p) ∂V.E.m := by
  have hp := V.E.inverse_preserves.iterate n
  have he := integral_map_of_stronglyMeasurable (μ := V.E.m) hp.measurable
    (measurable_heightSize hm).stronglyMeasurable
  rw [hp.map_eq] at he
  refine Eq.trans (integral_congr_ae ?_) he.symm
  refine Eventually.of_forall fun p => ?_
  simp only [heightSize,transported]
  rw [integral_add_right_eq_self (fun s => U ((backward T.B)^[n] p) s ^ 2)]

/-- Initial mean at any depth.
In particular, the small integrated bound in the readiness
condition persists without any loss of exponent. -/
theorem initial_mean_size (ha : 0 ≤ a) (hm : Measurable (uncurry U))
    (hw : ∀ x y, WeightedHeight (U (x,y)) a 0 K) (N : ℕ) :
    (∫ y, heightSize (V.plaqueMean (V.transported U N) y) ∂V.E.m.snd) ≤
      ∫ p, heightSize (U p) ∂V.E.m := by
  have hn := V.measurable_transport hm N
  exact (V.plaque_size hn (fun p => (V.transported_weight hw N p.1 p.2).ordinary ha
    (hn.comp (measurable_const.prodMk measurable_id)))).trans_eq (V.transported_size hm N)

end
end Flows.Framework.YoungStructure.Realization
