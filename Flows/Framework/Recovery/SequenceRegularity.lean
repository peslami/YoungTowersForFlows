module

public import Flows.Framework.Recovery.SobolevReturns

/-! # Sobolev bounds at each return depth -/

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

/-- Derivative of the transported plaque mean.
At fixed past all future coordinates have the same elapsed time.
Translate before averaging with the normalized plaque measure. -/
theorem mean_derivative (ha : 0 < a) (hm : Measurable (uncurry U))
    (hw : ∀ x y, WeightedHeight (U (x,y)) a 0 K)
    (hg : ∀ x y, ∃ h : SobolevLine (U (x,y)), WeightedHeight (deriv h.value) a 0 K)
    (n : ℕ) (y : ℕ → ι) :
    ∃ h : SobolevLine (V.plaqueMean (V.transported U n) y),
      WeightedHeight (deriv h.value) a (elapsed tail V.previousTime n y) K := by
  have hd (x : X) : ∃ h : SobolevLine (V.transported U n (x,y)),
      WeightedHeight (deriv h.value) a (elapsed tail V.previousTime n y) K := by
    let p := (backward T.B)^[n] (x,y)
    obtain ⟨h,hh⟩ := hg p.1 p.2
    have he := h.translated_weight hh (elapsed tail V.previousTime n y)
    rw [add_zero] at he
    exact he
  choose h hh using hd
  exact SobolevLine.mean (F := fun x => V.transported U n (x,y)) (V.plaque_mass y) ha
    ((V.measurable_transport hm n).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
    (fun x => V.transported_weight hw n x y) h hh

/-- Derivative of the sequence.
For a correction move the earlier mean to the later displacement.
The two derivative bounds now use the same weight. -/
theorem sequence_derivative (ha : 0 < a) (hm : Measurable (uncurry U))
    (hw : ∀ x y, WeightedHeight (U (x,y)) a 0 K)
    (hg : ∀ x y, ∃ h : SobolevLine (U (x,y)), WeightedHeight (deriv h.value) a 0 K)
    (N j : ℕ) (y : ℕ → ι) :
    ∃ h : SobolevLine (V.meanSequence U N j y),
      WeightedHeight (deriv h.value) a (elapsed tail V.previousTime (N+j) y) (2*K) := by
  have he := V.mean_derivative ha hm hw hg
  cases j with
  | zero =>
    obtain ⟨h,hh⟩ := he N y
    exact ⟨h,HeightBound.mono hh (by linarith [hh.1])⟩
  | succ j =>
    obtain ⟨h,hh⟩ := he (N+j+1) y
    obtain ⟨k,hk⟩ := he (N+j) (tail y)
    obtain ⟨w,hw'⟩ := k.translated_weight hk (V.previousTime y)
    exact h.difference_weight w hh hw'

/-- Uniform Sobolev estimate.
The bound is independent of the starting index, correction
index and symbolic past. -/
theorem sequence_sobolev (ha : 0 < a) (hm : Measurable (uncurry U))
    (hw : ∀ x y, WeightedHeight (U (x,y)) a 0 K)
    (hg : ∀ x y, ∃ h : SobolevLine (U (x,y)), WeightedHeight (deriv h.value) a 0 K)
    (N j : ℕ) (y : ℕ → ι) :
    ∃ h : SobolevLine (V.meanSequence U N j y), h.normH1 ≤ 2*(2*K) := by
  obtain ⟨h,hh⟩ := V.sequence_derivative ha hm hw hg N j y
  have hs : Measurable (V.meanSequence U N j y) := by
    exact Measurable.of_uncurry_left (V.measurable_sequence hm N j)
  exact ⟨h,h.norm_of_weight ha.le hs (V.sequence_weight hm hw N j y) hh⟩

end
end Flows.Framework.YoungStructure.Realization
