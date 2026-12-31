import Flows.Billiards3D.Landing.FrontLate

/-! # Invariant profiles for front landing -/

open Billiard3D MeasureTheory Set Filter Metric Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion FlightLayer
variable {T : Table} {h : T.FiniteHorizon} {d g : Phase T → ℝ} {δ α L : ℝ}

variable {P : Params} {ℓ : StdPair} {f : E3 × E3 → ℝ} {K N A c t : ℝ}

variable {X Y ι : Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {S : YoungStructure (flow h) X Y ι}
    {C a b ξ : ℝ}

/-- Landing by the invariant family.
Scale the profiles by the signed mass. The label measure and its
exponential delay integral are common to all the fronts. -/
theorem Late.landing (hw : Late h P K C) (hC : 0 < C)
    {B : Type} [MeasurableSpace B] {m : Measure B} {U : ProfileFamily B X Y}
    (hv : Represents S (vol h) U m A ξ 2 b) :
    ∃ E > 0, FrontLanding S P K E 1 P.γ b ξ := by
  let _ := hv.finite
  have hm := vol_unit h
  obtain ⟨j,_⟩ := nonempty_of_measure_ne_zero (hv.nonzero hm)
  let w := (m univ)⁻¹ • m
  let I := ∫ i, exp (b * U.delay i) ∂w
  let E := max C (max (m.real univ * A) I)
  have hc : C ≤ E := le_max_left _ _
  have hE := hC.trans_le hc
  have hA : m.real univ * A ≤ E := (le_max_left _ _).trans (le_max_right _ _)
  have hI : I ≤ E := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨E,hE,?_⟩
  intro ℓ hs hl f hf σ hr
  have hσ : |σ univ| ≤ 1 := by
    obtain ⟨h₁,_,hb⟩ := hs.weight hf
    let _ : IsFiniteMeasure ℓ.meas := ⟨h₁.trans_lt ENNReal.one_lt_top⟩
    have he := hr (fun _ => 1) measurable_const (by simp)
    simp only [signedTest_one,mul_one] at he
    have hu := norm_integral_le_of_norm_le_const
      (show ∀ᵐ x ∂ℓ.meas, ‖f x‖ ≤ 1 by simpa only [Real.norm_eq_abs] using hb)
    have hR := hs.pre.std.toIsGenStdPair.bdry_nonneg
    rw [← he,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+ℓ.bdry),
      Measure.real,h₁,ENNReal.toReal_one,one_mul] at hu
    exact (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right hR)).trans hu
  refine ⟨hE,one_pos,P.γ_pos,hv.positive,(hv.regular j).exponent,by norm_num,?_⟩
  intro δ hd hu
  have he : E ≤ E * δ ^ (-(1:ℝ)) := by
    rw [rpow_neg hd.le,rpow_one,← div_eq_mul_inv]
    exact (le_div_iff₀ hd).mpr (mul_le_of_le_one_right hE.le hu)
  refine ⟨{
    Label := B
    m := w
    mass := by simp [w,ENNReal.inv_mul_cancel (hv.nonzero hm) (measure_ne_top m univ)]
    U := U.scale (σ univ * m.real univ)
    regular := fun i => (hv.regular i).scale ?_ (hE.trans_le he)
    finite := hv.delay.smul_measure (ENNReal.inv_ne_top.mpr (hv.nonzero hm))
    delay := hI.trans he
    estimate := ?_ }⟩
  · rw [abs_mul,abs_of_nonneg measureReal_nonneg]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left measureReal_nonneg hσ) (hv.regular j).constant.le).trans (hA.trans he)
  intro L g hg t ht
  have hn := log_nonneg ((le_div_iff₀ hd).mpr (by simpa using hu) : 1 ≤ 1/δ)
  have ht' := (add_le_add (mul_le_mul_of_nonneg_right hc hn) hc).trans ht
  rw [hv.normalized hm (σ univ) hg ((by positivity : 0 ≤ C*log (1/δ)+C).trans ht')]
  exact (hw.signed hs hl hf hr hd hu hg ht').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hg.constant)) (by positivity))
end Flows.Billiards3D.Front
