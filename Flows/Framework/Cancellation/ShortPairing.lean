module

public import Flows.Framework.Cancellation.ShortObservation

/-! # Pairing the entry with the change of stable past -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
variable {v : X → ℝ → ℝ} {g : M → ℝ} {γ C r : ℝ}
variable {F G : X × (ℕ → ι) → ℝ → ℝ}

/-- Absolute integrability of the stable mean.
Bound its absolute value by the mean of the absolute values. -/
theorem stableMean_integrable (hm : Measurable (uncurry F))
    (hi : Integrable (uncurry F) (V.E.m.prod volume)) :
    Integrable (uncurry (V.stableMean F)) (T.ν.prod volume) := by
  apply (V.integral_stableMean hi).2.1.mono' (V.measurable_stableMean hm).aestronglyMeasurable
  exact Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]
    exact abs_integral_le_integral_abs

/-- Exchange of the two past averages.
At fixed future and height the product of the two means
can be integrated by averaging either factor first. -/
theorem stableMean_exchange (hf : Measurable (uncurry F))
    (hi : Integrable (uncurry F) (V.E.m.prod volume)) (hg : Measurable (uncurry G))
    (hb : ∀ p s, |G p s| ≤ 1) :
    let A := fun z : (X × (ℕ → ι)) × ℝ => F z.1 z.2 * V.stableMean G z.1.1 z.2
    let B := fun z : (X × (ℕ → ι)) × ℝ => V.stableMean F z.1.1 z.2 * G z.1 z.2
    Integrable A (V.E.m.prod volume) ∧ Integrable B (V.E.m.prod volume) ∧
      (∫ z, A z ∂V.E.m.prod volume) = ∫ z, B z ∂V.E.m.prod volume := by
  intro A B
  have hp : Measurable (fun z : (X × (ℕ → ι)) × ℝ => (z.1.1,z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hu (x s) : |V.stableMean G x s| ≤ 1 := by
    let _ : IsFiniteMeasure (V.E.K x) := ⟨(V.E.normalized x).trans_lt ENNReal.one_lt_top⟩
    refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) (integrable_const (1 : ℝ))
      (Eventually.of_forall fun y => hb (x,y) s)).trans_eq ?_)
    simp [integral_const,Measure.real,V.E.normalized]
  have ha : Integrable A (V.E.m.prod volume) := by
    refine hi.abs.mono' (hf.mul ((V.measurable_stableMean hg).comp hp)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    unfold A
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu _ _)
  have hc := V.stable_lift (V.stableMean_integrable hf hi)
  have hd : Integrable B (V.E.m.prod volume) := by
    refine hc.abs.mono' (((V.measurable_stableMean hf).comp hp).mul hg).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    unfold B
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb _ _)
  refine ⟨ha,hd,?_⟩
  refine (V.integral_stableMean (U := curry A) ha).2.2.symm.trans
    (Eq.trans ?_ (V.integral_stableMean (U := curry B) hd).2.2)
  simp only [uncurry,Function.curry,A,B,stableMean,integral_mul_const,integral_const_mul]

/-- Change of past at fixed height.
Average a bounded test against the normalized measure at the
common future, and subtract this average from the original test. -/
theorem stableMean_difference (hf : Measurable (uncurry F))
    (hi : Integrable (uncurry F) (V.E.m.prod volume)) (hg : Measurable (uncurry G))
    (hb : ∀ p s, |G p s| ≤ 1) :
    let D := fun z : (X × (ℕ → ι)) × ℝ =>
      ∫ y, F z.1 z.2 * (G z.1 z.2 - G (z.1.1,y) z.2) ∂V.E.K z.1.1
    Integrable D (V.E.m.prod volume) ∧
      (∫ z, F z.1 z.2 * G z.1 z.2 ∂V.E.m.prod volume) -
      (∫ z, V.stableMean F z.1.1 z.2 * G z.1 z.2 ∂V.E.m.prod volume) =
        ∫ z, D z ∂V.E.m.prod volume := by
  intro D
  obtain ⟨ha,_,he⟩ := V.stableMean_exchange hf hi hg hb
  have hj : Integrable (fun z => F z.1 z.2 * G z.1 z.2) (V.E.m.prod volume) := by
    refine hi.abs.mono' (hf.mul hg).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb _ _)
  have hd : D = fun z => F z.1 z.2 * G z.1 z.2 - F z.1 z.2 * V.stableMean G z.1.1 z.2 := by
    funext z
    let _ : IsFiniteMeasure (V.E.K z.1.1) :=
      ⟨(V.E.normalized _).trans_lt ENNReal.one_lt_top⟩
    have hm : Measurable fun y => G (z.1.1,y) z.2 :=
      hg.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    have hk : Integrable (fun y => G (z.1.1,y) z.2) (V.E.K z.1.1) :=
      (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb _ _)
    unfold D
    rw [integral_const_mul,integral_sub (integrable_const _) hk,integral_const]
    simp [Measure.real,V.E.normalized,mul_sub,stableMean]
  rw [hd,← he,← integral_sub hj ha]
  exact ⟨hj.sub ha,rfl⟩


/-- Height integrand for two stable pasts.
Use the first past in the inverse return, and compare the tests
at the same future and height with the two different pasts. -/
def shortGap (v : X → ℝ → ℝ) (n : ℕ) (t : ℝ) (g : M → ℝ)
    (p : X × (ℕ → ι)) (y : ℕ → ι) (s : ℝ) :=
  v ((backward T.B)^[n] p).1 (s + preceding (T := T) n p) *
    V.testDifference g (V.π p.2) t (p.1,y) s

/-- Height integral and second past.
At every first base point, the translated entry is integrable
in height and dominates half the absolute error. -/
theorem shortGap_integrable (hv : EntryEstimates T v γ C r) (hg : UnitLip g)
    (n : ℕ) (t : ℝ) (p : X × (ℕ → ι)) :
    Integrable (uncurry (V.shortGap v n t g p)) ((V.E.K p.1).prod volume) := by
  let _ := T.phase_borel
  let _ : IsFiniteMeasure (V.E.K p.1) := ⟨(V.E.normalized _).trans_lt ENNReal.one_lt_top⟩
  let x := ((backward T.B)^[n] p).1
  let f := fun s => v x (s + preceding (T := T) n p)
  have hm : Measurable (v x) := (hv.regular.1 x).continuous.measurable
  have hi := (((hv.height x).mono (le_max_right 1 C)).integral hm
    (zero_lt_one.trans_le (le_max_left _ _)) (le_max_left 1 C)
    (fun s h => hv.support _ s ((le_max_right _ _).trans h))).1
  have hf : Integrable f :=
    (measurePreserving_add_right volume _).integrable_comp_of_integrable hi
  have ht (w : (ℕ → ι) → Y) (hw : Measurable w) :
      Measurable (fun z : (ℕ → ι) × ℝ => g (ψ.act (t+z.2) (T.b (p.1,w z.1)))) :=
    (hg.control.continuous zero_lt_one).measurable.comp (ψ.measurable.comp
      ((measurable_const.add measurable_snd).prodMk
        (T.stable_origin.comp (measurable_const.prodMk (hw.comp measurable_fst)))))
  have hb (z : M) : |g z| ≤ 1 := by simpa using hg.control.bound z
  have hm' : Measurable (uncurry (V.shortGap v n t g p)) :=
    (hm.comp (measurable_snd.add measurable_const)).mul
      ((ht _ measurable_const).sub (ht _ V.measurable))
  refine ((hf.abs.mul_const 2).comp_snd (V.E.K p.1)).mono' hm'.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  simp only [uncurry,shortGap,Real.norm_eq_abs,abs_mul,testDifference]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    ((add_le_add (hb _) (hb _)).trans_eq (by norm_num))) (abs_nonneg _)

/-- Error at a fixed future and height.
Move the stable average from the transported entry to the test.
Integrate over the second past at the fixed future. -/
theorem short_pairing_height (hv : EntryEstimates T v γ C r) (hg : UnitLip g)
    (n : ℕ) (t : ℝ) :
    let D := fun z : (X × (ℕ → ι)) × ℝ => ∫ y, V.shortGap v n t g z.1 y z.2 ∂V.E.K z.1.1
    Integrable D (V.E.m.prod volume) ∧
      V.stableObservation v t g - V.stableObservation (V.stableTransfer n v) t g =
        ∫ z, D z ∂V.E.m.prod volume := by
  intro D
  let _ := T.phase_borel
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  let F := fun p s => v (stableReturn T n (p,s)).1.1 (stableReturn T n (p,s)).2
  let G := fun (p : X × (ℕ → ι)) s => g (ψ.act (t+s) (T.b (p.1,V.π p.2)))
  have hf : Measurable (uncurry F) := hv.measurable.comp (V.return_projection n).measurable
  have hi : Integrable (uncurry F) (V.E.m.prod volume) :=
    (V.return_projection n).integrable_comp_of_integrable hv.integrable
  have hm : Measurable (uncurry G) :=
    (hg.control.continuous zero_lt_one).measurable.comp (ψ.measurable.comp
      ((measurable_const.add measurable_snd).prodMk
        (T.stable_origin.comp ((measurable_fst.comp measurable_fst).prodMk
          (V.measurable.comp (measurable_snd.comp measurable_fst))))))
  have hb (p s) : |G p s| ≤ 1 := by
    simpa [G] using hg.control.bound (ψ.act (t+s) (T.b (p.1,V.π p.2)))
  have hj := (V.stableMean_exchange hf hi hm hb).2.1
  have he : V.stableObservation (V.stableTransfer n v) t g =
      ∫ z, V.stableMean F z.1.1 z.2 * G z.1 z.2 ∂V.E.m.prod volume :=
    (integral_prod _ hj).symm
  rw [(V.short_observation hv hg n t).2,he]
  exact V.stableMean_difference hf hi hm hb

/-- Observation error as a height pairing.
Integrate first in height with the two pasts fixed, then over
the second past, and finally over the original joint measure. -/
theorem short_pairing (hv : EntryEstimates T v γ C r) (hg : UnitLip g)
    (n : ℕ) (t : ℝ) :
    let D := fun p : X × (ℕ → ι) => ∫ y, ∫ s, V.shortGap v n t g p y s ∂volume ∂V.E.K p.1
    Integrable D V.E.m ∧
      V.stableObservation v t g - V.stableObservation (V.stableTransfer n v) t g =
        ∫ p, D p ∂V.E.m := by
  intro D
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  obtain ⟨hi,he⟩ := V.short_pairing_height hv hg n t
  have hu : (fun p : X × (ℕ → ι) => ∫ s, ∫ y, V.shortGap v n t g p y s ∂V.E.K p.1) = D := by
    funext p
    let _ : IsFiniteMeasure (V.E.K p.1) := ⟨(V.E.normalized _).trans_lt ENNReal.one_lt_top⟩
    exact (integral_integral_swap (f := V.shortGap v n t g p)
      (V.shortGap_integrable hv hg n t p)).symm
  rw [← hu]
  exact ⟨hi.integral_prod_left,he.trans (integral_prod _ hi)⟩

end
end Flows.Framework.YoungStructure.Realization
