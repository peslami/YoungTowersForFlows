module

public import Flows.Framework.Recovery.InitialMean

/-! # Size and integrability of the correction sequence -/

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

/-- Recovery sequence.
Start with the mean after the prescribed number of returns.
Each further term represents the change in the mean. -/
def meanSequence (U : X × (ℕ → ι) → ℝ → ℝ) (N : ℕ) :=
  V.corrections (fun n => V.plaqueMean (V.transported U n)) N

/-- Measurable corrections.
Measurability is preserved under the one-step translation. -/
theorem measurable_sequence (hm : Measurable (uncurry U)) (N j : ℕ) :
    Measurable (uncurry (V.meanSequence U N j)) := by
  have h (n : ℕ) := V.measurable_mean (V.measurable_transport hm n)
  cases j with
  | zero => exact h N
  | succ j => exact (h (N+j+1)).sub (V.measurable_move (h (N+j)))

private theorem section_measurable (hm : Measurable (uncurry F)) (y : ℕ → ι) :
    Measurable (F y) :=
  hm.comp (measurable_const.prodMk measurable_id)

/-- Common weighted estimate.
Both terms of a correction have the same displacement
after moving the earlier mean forward one return. -/
theorem sequence_weight (hm : Measurable (uncurry U))
    (hw : ∀ x y, WeightedHeight (U (x,y)) a 0 K) (N j : ℕ) (y : ℕ → ι) :
    WeightedHeight (V.meanSequence U N j y) a (elapsed tail V.previousTime (N+j) y) (2*K) := by
  have h (n : ℕ) (z : ℕ → ι) := V.mean_weight (V.measurable_transport hm n) z
    (fun x => V.transported_weight hw n x z)
  cases j with
  | zero => exact HeightBound.mono (h N y) (by linarith [(h N y).1])
  | succ j =>
    have ht := (h (N+j) (tail y)).translate (V.previousTime y)
    have hm' : Measurable (V.meanSequence U N (j+1) y) :=
      section_measurable (V.measurable_sequence hm N (j+1)) y
    exact (h (N+j+1) y).difference ht hm'

/-- Two integrability requirements.
The common bound controls both the absolute integral on the
product and the integral of the height norm over pasts. -/
theorem sequence_integrable (ha : 0 < a) (hm : Measurable (uncurry U))
    (hw : ∀ x y, WeightedHeight (U (x,y)) a 0 K) (N j : ℕ) :
    Integrable (uncurry (V.meanSequence U N j)) (V.E.m.snd.prod volume) ∧
    Integrable (fun y => heightSize (V.meanSequence U N j y)) V.E.m.snd := by
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  obtain ⟨_,_,hc⟩ := WeightedHeight.family ha
  have hn := V.measurable_sequence hm N j
  have he := V.sequence_weight hm hw N j
  exact ⟨(hc V.E.mass _ (elapsed tail V.previousTime (N+j)) _ hn (Eventually.of_forall he)).1,
    integrable_heightSize hn (fun y => (he y).ordinary ha.le
      (section_measurable hn y))⟩

/-- Integrated geometric bound.
The past measure has mass one, so no factor is lost on integration. -/
theorem sequence_decay {γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hL : 0 ≤ L)
    (hm : Measurable (uncurry U)) (hw : ∀ x y, WeightedHeight (U (x,y)) a 0 K)
    (he : ∀ x z y, WeightedHeight (fun s => U (x,y) s - U (z,y) s) a 0 (L*dist x z ^ γ))
    (N j : ℕ) :
    (∫ y, heightSize (V.meanSequence U N (j+1) y) ∂V.E.m.snd) ≤ 2*(L*(T.lam ^ γ)^(N+j)) := by
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  have hn := V.measurable_sequence hm N (j+1)
  refine (integral_mono (V.sequence_integrable ha hm hw N (j+1)).2
    (integrable_const (2*(L*(T.lam ^ γ)^(N+j)))) (fun y => ?_)).trans_eq ?_
  · have hm' : Measurable (V.meanSequence U N (j+1) y) :=
      section_measurable hn y
    have hd : WeightedHeight (V.meanSequence U N (j+1) y) a
        (elapsed tail V.previousTime (N+j+1) y) (2*(L*(T.lam ^ γ)^(N+j))) :=
      V.correction_decay ha hγ hL hm hw he N j y
    exact (hd.ordinary ha.le hm').size
  simp [integral_const,Measure.real,V.E.mass]

end
end Flows.Framework.YoungStructure.Realization
