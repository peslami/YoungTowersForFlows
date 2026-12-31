module

public import Flows.Framework.Eigenfunctions.EigenComparison
public import Flows.Framework.Eigenfunctions.EigenApproximation

/-! # The past coefficient of a suspension eigenfunction -/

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
open scoped NNReal
variable {b : ℝ} {W g : X → ℂ} {K : ℝ≥0}

/-- Integral error.
The future marginal after any number of inverse returns is
the original measure on the future. -/
theorem pastApprox_error
    (hw : Measurable W) (hi : Integrable W T.ν)
    (he : ∀ᵐ x ∂T.ν, W (T.F x) = Complex.exp (↑(b*T.B.timeS x)*Complex.I) * W x)
    (hg : Measurable g) (hg' : Integrable g T.ν) (hb : ∀ x, ‖g x‖ ≤ K)
    (n : ℕ) (z : X) {δ : ℝ}
    (hd : ∀ x : X, ∀ y : ℕ → ι,
      ‖V.correctedEigen b g ((backward T.B)^[n] (x,y)) -
        V.correctedEigen b g ((backward T.B)^[n] (z,y))‖ ≤ δ) :
    (∫ p, ‖V.correctedEigen b W p - V.pastApprox b g n z p.2‖ ∂V.E.m) ≤
      (∫ x, ‖W x - g x‖ ∂T.ν) + δ := by
  have hm : V.E.m univ = 1 := by rw [← Measure.snd_univ,V.E.mass]
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  have hf : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  have hs : MeasurePreserving Prod.snd V.E.m V.E.m.snd := ⟨measurable_snd,rfl⟩
  have hp := hf.comp (V.E.inverse_preserves.iterate n)
  have hu : Integrable (V.correctedEigen b W) V.E.m :=
    (hf.integrable_comp_of_integrable hi).mono (V.measurable_correctedEigen b hw).aestronglyMeasurable
      (.of_forall fun p => (V.norm_correctedEigen b W p).le)
  have h₁ := hs.integrable_comp_of_integrable (V.pastApprox_integrable b hg hb n z)
  have h₂ := hp.integrable_comp_of_integrable (hi.sub hg').norm
  refine (integral_mono_ae (hu.sub h₁).norm (h₂.add (integrable_const δ))
    (V.pastApprox_bound he n z hd)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add h₂ (integrable_const δ), integral_const,Measure.real,hm,
    ENNReal.toReal_one,one_smul]
  congr 1
  exact (integral_map hp.measurable.aemeasurable
    ((hi.sub hg').norm.aestronglyMeasurable.mono_measure hp.map_eq.le)).symm.trans
      (by rw [hp.map_eq]; rfl)

/-- For Lemma 7.1. Past coefficient.
The closed range of composition with the past projection
contains all limits of the reference-future approximations. -/
theorem past_coefficient (hw : Measurable W) (hi : MemLp W 2 T.ν)
    (he : ∀ᵐ x ∂T.ν, W (T.F x) = Complex.exp (↑(b*T.B.timeS x)*Complex.I) * W x) :
    ∃ U : (ℕ → ι) → ℂ, Measurable U ∧
      V.correctedEigen b W =ᵐ[V.E.m] U ∘ Prod.snd := by
  let _ := T.future.1
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  have hj := hi.integrable (by norm_num)
  have hf : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  have hs : MeasurePreserving Prod.snd V.E.m V.E.m.snd := ⟨measurable_snd,rfl⟩
  have hu : Integrable (V.correctedEigen b W) V.E.m :=
    (hf.integrable_comp_of_integrable hj).mono (V.measurable_correctedEigen b hw).aestronglyMeasurable
      (.of_forall fun p => (V.norm_correctedEigen b W p).le)
  suffices h : ∃ U : (ℕ → ι) → ℂ, Measurable U ∧ Integrable U V.E.m.snd ∧
      V.correctedEigen b W =ᵐ[V.E.m] U ∘ Prod.snd by
    obtain ⟨U,hU,_,h⟩ := h
    exact ⟨U,hU,h⟩
  apply factor_of_integral_approx hs hu
  intro ε hε
  obtain ⟨g,K,hl,hb,hg,ha⟩ := eigen_lipschitz_approx hj (half_pos hε)
  obtain ⟨n,hn⟩ := V.corrected_depth b hl hb (half_pos hε)
  obtain ⟨z,_⟩ := nonempty_of_measure_ne_zero (show T.ν univ ≠ 0 by simp [T.mass])
  have hm := hl.continuous.measurable
  refine ⟨_,V.pastApprox_integrable b hm hb n z,?_⟩
  exact (V.pastApprox_error hw hj he hm hg hb n z (fun x => hn x z)).trans_lt (by linarith)

end
end Flows.Framework.YoungStructure.Realization
