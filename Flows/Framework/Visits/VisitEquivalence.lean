module

public import Flows.Framework.Visits.Frequency
public import Flows.Framework.Visits.WeightIteration

/-! # Characterization by integrable weights

The growth constant, decay constant and bound for the integral are
uniform over all sufficiently small positive parameters.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Visits
variable {X : Type*} {F : X → X} {Z : Set X} {w : X → ℝ} {C c ε : ℝ}
variable [MeasurableSpace X] {ν : Measure X}

/-- Weights from exponential frequency. The real
weight is at least one everywhere. For the iteration remove all forward
preimages of the exceptional set in the one-step estimate. -/
theorem Often.weights (h : Often F Z ν) (hf : MeasurePreserving F ν ν)
    (hz : MeasurableSet Z) (hν : ν univ = 1) : Weights F Z ν := by
  obtain ⟨a,c,C,ha,hc,hC,h⟩ := h
  let A := a⁻¹
  let L := max A (max (Real.exp A * A) (cost C c).toReal)
  have hA : 0 < A := inv_pos.mpr ha
  have hL : 0 < L := hA.trans_le (le_max_left _ _)
  refine ⟨L,1,min 1 (c/2),hL,one_pos,lt_min one_pos (by positivity),?_⟩
  intro ε he hu
  obtain ⟨he1,he2⟩ := le_min_iff.mp hu
  have hi := envelope_integral hf.measurable hz hν ha hC he he2 h
  have hs := weight_step hf hz (ne_top_of_le_ne_top (cost_finite C hc) hi)
  have hw (x : X) : 1 ≤ weight F Z A ε x := le_max_left _ _
  refine ⟨weight F Z A ε,measurable_const.max
    (measurable_envelope hf.measurable hz A ε).ennreal_toReal,hw,?_,?_⟩
  · have hl : cost C c ≤ ENNReal.ofReal L := by
      exact (ENNReal.ofReal_toReal (cost_finite C hc)).symm.le.trans
        (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _)))
    refine (lintegral_mono ?_).trans (hi.trans hl)
    intro x
    by_cases hx : envelope F Z A ε x = ⊤
    · exact le_top.trans_eq hx.symm
    · change ENNReal.ofReal (weight F Z A ε x) ≤ envelope F Z A ε x
      rw [weight_eq hx, ENNReal.ofReal_toReal hx]
  · intro n _
    filter_upwards [ae_all_iff.mpr fun j : ℕ => (hf.iterate j).quasiMeasurePreserving.ae hs]
      with x hx
    have hn (y : X) := zero_le_one.trans (hw y)
    exact iterate_steps hL he hn (fun j => split_step hA he he1 (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _)) (hn _) (hx j)) n

/-- Lemma 3.2 (Weighted visits, equivalence). The decay of the
measure of the visit deficit is equivalent to the two weight estimates. -/
theorem often_iff_weights (hf : MeasurePreserving F ν ν) (hz : MeasurableSet Z)
    (hν : ν univ = 1) : Often F Z ν ↔ Weights F Z ν :=
  ⟨fun h => h.weights hf hz hν,fun h => h.often hf⟩

end Flows.Framework.Visits
