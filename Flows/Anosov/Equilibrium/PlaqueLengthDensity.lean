module

public import Flows.Anosov.Equilibrium.AppendixGeometricLength
public import Flows.Anosov.Equilibrium.AppendixUnitLine
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # A density with respect to arclength for the geometric potential -/

@[expose] public section
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Normal

/-- Arclength density.
Keep the Radon–Nikodym derivative between the two length bounds,
including at points of its exceptional set. -/
def lengthDensity (μ : Measure ℝ) (c C x : ℝ) : ℝ :=
  max c (min C (μ.rnDeriv volume x).toReal)

/-- Density on the whole line.
Apply the two comparisons on Borel sets of finite length. They put
the derivative between the bounds almost everywhere, so truncation
preserves the measure even on the entire line. -/
theorem length_density {μ : Measure ℝ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ Z : Set ℝ, MeasurableSet Z →
      ENNReal.ofReal c * volume Z ≤ μ Z ∧ μ Z ≤ ENNReal.ofReal C * volume Z) :
    Measurable (lengthDensity μ c C) ∧
      (∀ x, c ≤ lengthDensity μ c C x ∧ lengthDensity μ c C x ≤ C) ∧
      (fun x => ENNReal.ofReal (lengthDensity μ c C x)) =ᵐ[volume] μ.rnDeriv volume ∧
      μ = volume.withDensity (fun x => ENNReal.ofReal (lengthDensity μ c C x)) := by
  have hu : μ ≤ C.toNNReal • (volume : Measure ℝ) :=
    Measure.le_iff.mpr fun s hs => (h s hs).2
  let _ : SigmaFinite μ := Measure.sigmaFinite_of_le _ hu
  have ha : μ ≪ volume :=
    (Measure.absolutelyContinuous_of_le hu).trans Measure.smul_absolutelyContinuous
  have he := μ.withDensity_rnDeriv_eq volume ha
  have hl : (fun _ => ENNReal.ofReal c) ≤ᵐ[volume] μ.rnDeriv volume := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun s hs _ => ?_
    rw [setLIntegral_const,← withDensity_apply _ hs,he]
    exact (h s hs).1
  have hr : μ.rnDeriv volume ≤ᵐ[volume] (fun _ => ENNReal.ofReal C) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv volume)
      fun s hs _ => ?_
    rw [setLIntegral_const,← withDensity_apply _ hs,he]
    exact (h s hs).2
  have hd : c ≤ C := by
    obtain ⟨x,hx,hx'⟩ := (hl.and hr).exists
    exact (ENNReal.ofReal_le_ofReal_iff hC.le).mp (hx.trans hx')
  have hm : Measurable (lengthDensity μ c C) :=
    measurable_const.max (measurable_const.min (μ.measurable_rnDeriv volume).ennreal_toReal)
  have hf : (fun x => ENNReal.ofReal (lengthDensity μ c C x)) =ᵐ[volume] μ.rnDeriv volume := by
    filter_upwards [hl,hr] with x hx hy
    have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy
    have h₁ : c ≤ (μ.rnDeriv volume x).toReal := by
      simpa only [ENNReal.toReal_ofReal hc.le] using ENNReal.toReal_mono ht hx
    have h₂ : (μ.rnDeriv volume x).toReal ≤ C := by
      simpa only [ENNReal.toReal_ofReal hC.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
    rw [lengthDensity,min_eq_right h₂,max_eq_right h₁,ENNReal.ofReal_toReal ht]
  exact ⟨hm,fun x => ⟨le_max_left _ _,max_le hd (min_le_left _ _)⟩,hf,
    he.symm.trans (withDensity_congr_ae hf.symm)⟩

variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {a r : ℝ}

/-- Lemma A.5 (Length and the geometric potential).
At a fixed positive radius the same two positive constants bound the
density at every arclength coordinate on every complete unstable line. -/
theorem geometric_length_density (A : Flow M) (ha : 0 < a) (hr : 0 < r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ D : LeafDistance A ℝ a, D.UnitLine →
      let μ := D.leafMeasure ha (potential A) 0 r
      let H := lengthDensity μ c C
      Measurable H ∧ (∀ x, c ≤ H x ∧ H x ≤ C) ∧
        (fun x => ENNReal.ofReal (H x)) =ᵐ[volume] μ.rnDeriv volume ∧
        μ = volume.withDensity (fun x => ENNReal.ofReal (H x)) := by
  obtain ⟨c,C,hc,hC,h⟩ := geometric_length A ha hr
  exact ⟨c,C,hc,hC,fun D hD => length_density hc hC (h D (hD.arc ha))⟩

end Flows.Anosov.Flow.LeafDistance
