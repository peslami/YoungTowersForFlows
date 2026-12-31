module

public import Flows.Framework.Obstructions.ObstructionLaplaceTower
public import Flows.Framework.Towers.Realization

/-! # Projection of the return series to the stable quotient -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped Topology ENNReal
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Tower
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι} (V : T.Realization)
    {χ : ℝ → ℝ} {z : ℂ} {F G : X → ℂ}

/-- Simultaneous projection of all arrivals.
Pull back the two representative identities by each forward return. -/
theorem arrival_projection :
    ∀ᵐ p ∂V.E.m, ∀ n : ℕ, (V.D.R^[n] p).1 = T.F^[n] p.1 ∧
      elapsed V.D.R V.D.r n p = elapsed T.F T.B.timeS n p.1 := by
  have hh := ae_all_iff.mpr fun j : ℕ =>
    (V.preserves.iterate j).quasiMeasurePreserving.ae (V.forward_eq.and V.roof_eq)
  filter_upwards [hh] with p hp
  have he (j : ℕ) : (V.D.R^[j] p).1 = T.F^[j] p.1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply',iterate_succ_apply',(hp j).1,← ih]
      rfl
  intro n
  refine ⟨he n,?_⟩
  rw [elapsed_eq,elapsed_eq]
  exact Finset.sum_congr rfl fun j _ => (hp j).2.trans (congrArg T.B.timeS (he j))

/-- Return coefficient on the quotient.
Use the marginal identity after removing the exceptional set of section points. -/
theorem arrival_integral (hF : Measurable F) (hG : Measurable G) (z : ℂ) (n : ℕ) :
    (∫ p, arrivalTerm V.D.R V.D.r (F ∘ Prod.fst) (G ∘ Prod.fst) z n p ∂V.E.m) =
      ∫ x, arrivalTerm T.F T.B.timeS F G z n x ∂T.ν := by
  have ht := measurable_elapsed T.strips.invariant.measurable T.timeS (n+1)
  have hm : Measurable (arrivalTerm T.F T.B.timeS F G z n) :=
    (hF.mul (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp ht)))).mul
      (hG.comp (T.strips.invariant.measurable.iterate _))
  have he : V.E.m.map Prod.fst = T.ν := V.E.marginal
  conv_rhs => rw [← he,integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [arrival_projection V] with p hp
  simp only [arrivalTerm,comp_apply,(hp (n+1)).1,(hp (n+1)).2]

include V in
/-- Absolute convergence of the quotient series.
Bound the section integrals before projecting to futures. -/
theorem summable_arrivals (hF : Measurable F) (hf : ∀ x, ‖F x‖ ≤ 1)
    (hG : Measurable G) (hg : ∀ x, ‖G x‖ ≤ 1) (hz : 0 < z.re) :
    Summable (fun n : ℕ => ∫ x, arrivalTerm T.F T.B.timeS F G z n x ∂T.ν) := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have hs := (arrival_series V.D (m := V.E.m) (hF.comp measurable_fst)
    (fun p => hf p.1) (hG.comp measurable_fst) (fun p => hg p.1) hz).2.summable
  exact hs.congr fun n => arrival_integral V hF hG z n

/-- Normalization on the quotient.
The modified return time has the same mean as the original stable roof. -/
theorem integral_lift (u : (X × (ℕ → ι)) × ℝ → ℂ) :
    (∫ w, u w ∂V.towerMeasure) =
    (∫ w in region V.D.r, u w ∂V.E.m.prod volume) / ↑(∫ x, T.B.timeS x ∂T.ν) := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have hm := (V.E.mean T.timeS T.integrable T.positive T.lower_ae).2.2
  have hn : 0 ≤ ∫ x, T.B.timeS x ∂T.ν :=
    integral_nonneg_of_ae (T.lower_ae.mono fun _ h => T.positive.le.trans h)
  rw [Realization.towerMeasure,← lift_congr V.roof_eq,lift,
    lintegral_congr_ae (V.roof_eq.mono fun _ h => congrArg ENNReal.ofReal h),
    hm,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hn,
    Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

end
end Flows.Framework.YoungStructure.Obstruction
