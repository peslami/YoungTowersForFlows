module

public import Flows.Framework.Replacement.ArrivalObservation
public import Flows.Framework.Cancellation.ShortError

/-! # The averaging error at a fixed delay -/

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
open Function Topology
open NaturalExtension
variable {v : X → ℝ → ℝ} {g : M → ℝ} {L : ℝ}
variable {B γ D : ℝ}
variable {χ : ℝ → ℝ} {K : ℝ}
variable {A c R : ℝ} {U W : X × (ℕ → ι) → ℝ → ℝ}
open Recovery

/-- Change of past at arrival.
The density uses the original past. Only the phase of the
second test value uses the new past. -/
def arrivalGap (U : X × (ℕ → ι) → ℝ → ℝ) (t : ℝ) (g : M → ℝ)
    (p : X × (ℕ → ι)) (y : ℕ → ι) (s : ℝ) :=
  U p s * V.testDifference g (V.π p.2) t (p.1,y) s

/-- Integration at a fixed base point.
A bounded section vanishing outside a finite interval
is integrable against height and the second past. -/
theorem arrivalGap_integrable (hm : Measurable (uncurry U)) (hb : ∀ p s, |U p s| ≤ B)
    (hg : UnitLip g) (t : ℝ) (p : X × (ℕ → ι)) {a b : ℝ}
    (hs : ∀ s, U p s ≠ 0 → s ∈ Ico a b) :
    Integrable (uncurry (V.arrivalGap U t g p)) ((V.E.K p.1).prod volume) := by
  let _ := T.phase_borel
  let _ : IsFiniteMeasure (V.E.K p.1) := ⟨(V.E.normalized _).trans_lt ENNReal.one_lt_top⟩
  have hu : Measurable (U p) := hm.comp (measurable_const.prodMk measurable_id)
  have hf : Integrable (U p) := by
    rw [← integrableOn_iff_integrable_of_support_subset (s := Ico a b) (fun s h => hs s h)]
    exact (integrableOn_const (C := B) (by simp [Real.volume_Ico])).mono'
      hu.aestronglyMeasurable.restrict (ae_of_all _ fun s => (Real.norm_eq_abs _).le.trans (hb p s))
  have ht (w : (ℕ → ι) → Y) (hw : Measurable w) :
      Measurable (fun z : (ℕ → ι) × ℝ => g (ψ.act (t+z.2) (T.b (p.1,w z.1)))) :=
    (hg.control.continuous zero_lt_one).measurable.comp (ψ.measurable.comp
      ((measurable_const.add measurable_snd).prodMk
        (T.stable_origin.comp (measurable_const.prodMk (hw.comp measurable_fst)))))
  have hb (z : M) : |g z| ≤ 1 := by simpa using hg.control.bound z
  have hm' : Measurable (uncurry (V.arrivalGap U t g p)) :=
    (hu.comp measurable_snd).mul
      ((ht _ measurable_const).sub (ht _ V.measurable))
  refine ((hf.abs.mul_const 2).comp_snd (V.E.K p.1)).mono' hm'.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  simp only [uncurry,arrivalGap,Real.norm_eq_abs,abs_mul,testDifference]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    ((add_le_add (hb _) (hb _)).trans_eq (by norm_num))) (abs_nonneg _)


/-- Integrated change of past.
At fixed future integrate in the new past against its
normalized conditional measure, then in the original pair. -/
theorem arrival_pairing (hf : Measurable (uncurry U))
    (hi : Integrable (uncurry U) (V.E.m.prod volume)) (hu : ∀ p s, |U p s| ≤ B)
    (hs : ∀ p, ∃ a b, ∀ s, U p s ≠ 0 → s ∈ Ico a b) (hg : UnitLip g) (t : ℝ) :
    let D := fun p : X × (ℕ → ι) => ∫ y, ∫ s, V.arrivalGap U t g p y s ∂volume ∂V.E.K p.1
    Integrable D V.E.m ∧
      (∫ z, U z.1 z.2 * g (ψ.act (t+z.2) (T.b (z.1.1,V.π z.1.2))) ∂V.E.m.prod volume) -
        V.stableObservation (V.stableMean U) t g = ∫ p, D p ∂V.E.m := by
  intro D
  let _ := T.phase_borel
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  let G := fun (p : X × (ℕ → ι)) s => g (ψ.act (t+s) (T.b (p.1,V.π p.2)))
  have hm : Measurable (uncurry G) :=
    (hg.control.continuous zero_lt_one).measurable.comp (ψ.measurable.comp
      ((measurable_const.add measurable_snd).prodMk
        (T.stable_origin.comp ((measurable_fst.comp measurable_fst).prodMk
          (V.measurable.comp (measurable_snd.comp measurable_fst))))))
  have hb (p s) : |G p s| ≤ 1 := by
    simpa [G] using hg.control.bound (ψ.act (t+s) (T.b (p.1,V.π p.2)))
  have hj := (V.stableMean_exchange hf hi hm hb).2.1
  have he : V.stableObservation (V.stableMean U) t g =
      ∫ z, V.stableMean U z.1.1 z.2 * G z.1 z.2 ∂V.E.m.prod volume :=
    (integral_prod _ hj).symm
  rw [he]
  obtain ⟨hj',he'⟩ := V.stableMean_difference hf hi hm hb
  have hd : (fun p : X × (ℕ → ι) => ∫ s, ∫ y, V.arrivalGap U t g p y s ∂V.E.K p.1) = D := by
    funext p
    obtain ⟨a,b,hh⟩ := hs p
    let _ : IsFiniteMeasure (V.E.K p.1) := ⟨(V.E.normalized _).trans_lt ENNReal.one_lt_top⟩
    exact (integral_integral_swap (f := V.arrivalGap U t g p)
      (V.arrivalGap_integrable hf hu hg t p hh)).symm
  rw [← hd]
  exact ⟨hj'.integral_prod_left,he'.trans (integral_prod _ hj')⟩

end
end Flows.Framework.YoungStructure.Realization
