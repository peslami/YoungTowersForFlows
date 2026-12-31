module

public import Flows.Framework.Mixing.PlaqueRepresentation

/-! # Exponential equidistribution implies approximate landing -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}
universe v
variable [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {T : YoungStructure ψ X Y ι} {σ : SignedMeasure M} {C A a c δ : ℝ}
variable {μ : Measure M} {P d q t : ℝ} {g : M → ℝ}
variable {B : Type v} [MeasurableSpace B] {m : Measure B} {U : ProfileFamily B X Y}

/-- Exponential cutoff. A logarithmic lower
bound on time converts the exponential error to a linear scale
error. The same cutoff makes the time nonnegative. -/
theorem landing_cutoff (hC : 0 < C) (hd : 0 < d) (hc : 1/d ≤ C)
    (hδ : 0 < δ) (hs : δ ≤ 1) (ht : C * Real.log (1/δ) + C ≤ t) :
    0 ≤ t ∧ Real.exp (-d*t) ≤ δ := by
  have hl : 0 ≤ Real.log (1/δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ).mpr (by simpa using hs))
  have ht' : C * Real.log (1/δ) ≤ t := by linarith
  refine ⟨(mul_nonneg hC.le hl).trans ht',?_⟩
  have h := (mul_le_mul_of_nonneg_right hc hl).trans ht'
  rw [one_div,inv_mul_eq_div,div_le_iff₀ hd,one_div,Real.log_inv] at h
  exact (Real.exp_le_exp.mpr (show -d*t ≤ Real.log δ by nlinarith)).trans_eq (Real.exp_log hδ)

namespace Represents
variable (h : Represents T μ U m K α R c)
include h

/-- A single family at all scales. Both scale
exponents can be taken equal to one. The upper constant controls
the regularity, the delay integral and the time cutoff. -/
theorem landing (hm : μ univ = 1) (he : Equidistributes ψ μ σ) :
    Lands.{v} T σ := by
  obtain ⟨P,d,hp,hd,he⟩ := he
  let _ := h.finite
  let w := (m univ)⁻¹ • m
  let a := σ univ * m.real univ
  let I := ∫ b, Real.exp (c * U.delay b) ∂w
  let C := max (max P (1/d)) (max (|a| * K) I)
  have hP : P ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC := hp.trans_le hP
  have hcut : 1/d ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hK : |a| * K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hI : I ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨b,_⟩ := nonempty_of_measure_ne_zero (h.nonzero hm)
  refine ⟨C,1,1,c,α,R,hC,one_pos,one_pos,h.positive,(h.regular b).exponent,
    (h.regular b).radius,fun δ hδ hs => ?_⟩
  have hδ' : C ≤ C * δ ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg hδ.le,Real.rpow_one,← div_eq_mul_inv]
    exact (le_div_iff₀ hδ).mpr (mul_le_of_le_one_right hC.le hs)
  refine ⟨{
    Label := B
    m := w
    mass := by simp [w,ENNReal.inv_mul_cancel (h.nonzero hm) (measure_ne_top m univ)]
    U := U.scale a
    regular := fun b => (h.regular b).scale (hK.trans hδ') (hC.trans_le hδ')
    finite := h.delay.smul_measure (ENNReal.inv_ne_top.mpr (h.nonzero hm))
    delay := hI.trans hδ'
    estimate := ?_ }⟩
  intro L g hg t ht
  obtain ⟨ht',he'⟩ := landing_cutoff hC hd hcut hδ hs ht
  rw [h.normalized hm (σ univ) hg ht',Real.rpow_one]
  have hl := hg.constant
  exact (he L g hg t ht').trans (mul_le_mul
    (mul_le_mul_of_nonneg_right hP (by positivity)) he' (Real.exp_pos _).le (by positivity))

end Represents
end Flows.Framework
