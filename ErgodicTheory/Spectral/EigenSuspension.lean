module

public import ErgodicTheory.Suspension.Suspension
public import ErgodicTheory.Spectral.EigenCrossing
public import ErgodicTheory.Spectral.StrongContinuity

/-! # Eigenfunctions on the suspension over the full section -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Flows.Framework.Tower.Suspension

variable {P : Type*} [MeasurableSpace P] {m : Measure P} [IsFiniteMeasure m]
  (D : Suspension P) {b : ℝ} {f : P × ℝ → ℂ}
  (hf : Measurable f)
  (hfin : (∫⁻ p, ENNReal.ofReal (D.r p) ∂m) ≠ ∞)
  (he : ∀ t : ℝ, ∀ᵐ z ∂lift m D.r,
    f (D.flow.act t z) = Complex.exp (↑(b*t)*Complex.I) * f z)

include hf hfin he in
/-- Time sections. Remove the normalization before
interchanging time and the initial point. Only the starting height
is restricted to the roof interval. -/
theorem eigen_sections :
    ∀ᵐ p ∂m, ∀ᵐ s ∂volume.restrict (Ico 0 (D.r p)), ∀ᵐ t ∂volume,
      f (D.reduce (p,s+t)) = Complex.exp (↑(b*t)*Complex.I) * f (p,s) := by
  let Q := fun (t : ℝ) (z : P × ℝ) =>
    f (D.flow.act t z) = Complex.exp (↑(b*t)*Complex.I) * f z
  have hQ : MeasurableSet {x : ℝ × (P × ℝ) | Q x.1 x.2} :=
    measurableSet_eq_fun (hf.comp D.flow.measurable)
      (((measurable_const.mul measurable_fst).complex_ofReal.mul measurable_const).cexp.mul
        (hf.comp measurable_snd))
  have h : ∀ᵐ t ∂volume, ∀ᵐ z ∂(m.prod volume).restrict (region D.r), Q t z :=
    .of_forall fun t => (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr hfin)).mp (he t)
  have hs := (Measure.ae_ae_comm (p := Q) hQ).mp h
  rw [ae_restrict_iff' (measurable_region D.measurable)] at hs
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with p hp
  apply (ae_restrict_iff' measurableSet_Ico).mpr
  filter_upwards [hp] with s hs
  intro hm
  have hz : (p,s) ∈ region D.r := hm
  filter_upwards [hs hz] with t ht
  change f (D.advance t (p,s)) = _ at ht
  rw [advance, ite_eq_left hz] at ht
  exact ht

include hf hfin he in
/-- Return equation. Reduction is the identity
below the roof. Above it use one return before reducing. -/
theorem eigen_return (hR : MeasurePreserving D.R m m) :
    ∃ Z : P → ℂ, Measurable Z ∧
      (∀ᵐ p ∂m, ∀ᵐ s ∂volume.restrict (Ico 0 (D.r p)),
        f (p,s) = Complex.exp (↑(b*s)*Complex.I) * Z p) ∧
      ∀ᵐ p ∂m, Z (D.R p) = Complex.exp (↑(b*D.r p)*Complex.I) * Z p := by
  have H := D.eigen_sections hf hfin he
  apply eigen_base hR D.measurable (.of_forall fun p => D.positive.trans_le (D.lower p)) hf
  · filter_upwards [H] with p hp
    filter_upwards [hp] with s hs
    filter_upwards [hs] with t ht
    intro hm
    rwa [D.reduce_of_mem (show (p,s+t) ∈ region D.r from hm)] at ht
  · filter_upwards [H] with p hp
    filter_upwards [hp] with s hs
    filter_upwards [hs] with t ht
    intro hm
    have hr := D.reduce_return p (s+t-D.r p)
    rw [add_sub_cancel, D.reduce_of_mem (show (D.R p,s+t-D.r p) ∈ region D.r from hm)] at hr
    rwa [hr] at ht

/-- Strong continuity on the normalized tower.
The positive finite mean gives a finite suspension measure. -/
theorem continuous_action (hR : MeasurePreserving D.R m m)
    (h0 : (∫⁻ p, ENNReal.ofReal (D.r p) ∂m) ≠ 0)
    (hmean : (∫⁻ p, ENNReal.ofReal (D.r p) ∂m) ≠ ∞)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : Lp E 2 (lift m D.r)) :
    Continuous (fun t => Lp.compMeasurePreserving _ (D.preserves hR t) g) := by
  let _ : IsFiniteMeasure (lift m D.r) :=
    ⟨by rw [lift_mass m D.measurable h0 hmean]; exact ENNReal.one_lt_top⟩
  exact D.flow.strongly_continuous (D.preserves hR) g

omit [IsFiniteMeasure m] in
/-- Representatives. The null set can depend
on the fixed time in the operator equation. -/
theorem eigen_representative {μ : Measure (P × ℝ)}
    (h : ∀ t, MeasurePreserving (D.flow.act t) μ μ)
    (g : Lp ℂ 2 μ)
    (hg : ∀ t : ℝ, Lp.compMeasurePreserving _ (h t) g =
      Complex.exp (↑(b*t)*Complex.I) • g) (t : ℝ) :
    ∀ᵐ z ∂μ, g (D.flow.act t z) = Complex.exp (↑(b*t)*Complex.I) * g z := by
  have hcomp := Lp.coeFn_compMeasurePreserving g (h t)
  rw [hg] at hcomp
  exact hcomp.symm.trans (Lp.coeFn_smul _ g)

end Flows.Framework.Tower.Suspension
