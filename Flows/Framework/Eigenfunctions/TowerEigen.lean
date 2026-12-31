module

public import Flows.Framework.Eigenfunctions.EigenFactor
public import Flows.Framework.Eigenfunctions.EigenCoefficient

/-! # Strong continuity and eigenfunctions of the realized suspension -/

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

/-- Lemma 7.1 (Strong continuity on the realized suspension).
The normalized tower has finite mass. The real Hilbert space
formulation also covers complex observables. -/
theorem tower_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Lp E 2 V.towerMeasure) :
    Continuous (fun t => Lp.compMeasurePreserving _ (V.tower_preserves t) f) := by
  let _ : IsFiniteMeasure V.towerMeasure := ⟨by rw [V.tower_mass]; exact ENNReal.one_lt_top⟩
  exact V.D.flow.strongly_continuous V.tower_preserves f

/-- Lemma 7.1 (Eigenfunctions).
The coefficient at the stable origin depends only on the future.
At the unstable origin it depends only on the symbolic past. -/
theorem tower_eigen {b : ℝ} (f : Lp ℂ 2 V.towerMeasure)
    (he : ∀ t : ℝ, Lp.compMeasurePreserving _ (V.tower_preserves t) f =
      Complex.exp (↑(b*t)*Complex.I) • f) :
    ∃ (W : X → ℂ) (U : (ℕ → ι) → ℂ), Measurable W ∧ Measurable U ∧ MemLp W 2 T.ν ∧
      (∀ᵐ z ∂V.towerMeasure, f z = Complex.exp (↑(b*z.2)*Complex.I) * W z.1.1) ∧
      (∀ᵐ x ∂T.ν, W (T.F x) = Complex.exp (↑(b*T.B.timeS x)*Complex.I) * W x) ∧
      (∀ᵐ p ∂V.E.m, V.correctedEigen b W p = U p.2) ∧
      ∀ᵐ p ∂T.ν.prod V.E.m.snd,
        Complex.exp (↑(-b*T.B.shift p.1 (V.π p.2))*Complex.I) * W p.1 = U p.2 := by
  have h := V.D.eigen_representative V.tower_preserves f he
  obtain ⟨W,hw,hi,hv,hr⟩ := V.E.eigen_coefficient T.strips.invariant.measurable
    T.timeS T.integrable T.positive T.lower_ae V.preserves V.forward_eq V.roof_eq
    (Lp.stronglyMeasurable f).measurable (Lp.memLp f) h
  obtain ⟨U,hu,hU⟩ := V.past_coefficient hw hi hr
  obtain ⟨_,_,hd⟩ := V.product_le_joint
  exact ⟨W,U,hw,hu,hi,hv,hr,hU,ae_mono hd (Measure.smul_absolutelyContinuous.ae_le hU)⟩

end
end Flows.Framework.YoungStructure.Realization
