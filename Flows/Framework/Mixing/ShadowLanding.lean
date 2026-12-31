module

public import Flows.Framework.Mixing.ShadowFamily

/-! # Landing from signed shadowing

Use a representation of the invariant mean with one fixed
label measure. At each scale multiply the profiles by the
averaged mass of the approximating densities and compensate
for the normalization of the labels. -/

@[expose] public section
open MeasureTheory Set Function Real
open scoped ENNReal
noncomputable section
namespace Flows.Framework.YoungStructure.Realization
universe w v
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y : Type*} {ι : Type v} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {V : T.Realization}
variable {C A a α δ P d K ξ c : ℝ} {σ : SignedMeasure M}

/-- Uniform landing parameters.
Fix the invariant representation and the correlation rate.
The prefactor then precedes the choice of signed measure.
The growth and accuracy exponents are unchanged. -/
theorem shadow_parameters {B : Type v} [MeasurableSpace B] {m : Measure B}
    {U : ProfileFamily B X Y} (h : Represents T V.phaseMeasure U m K ξ 2 c)
    (hC : 0 < C) (hA : 0 < A) (ha : 0 < a) (hP : 0 < P) (hd : 0 < d)
    (hr : ∀ {f : M → ℝ} {K : ℝ}, V.UnstableRegular f K α →
      ∀ {g : M → ℝ} {L : ℝ}, HolderControl g 1 L → ∀ t : ℝ, 0 ≤ t →
        ‖correlation ψ V.phaseMeasure f g t‖ ≤ P * K * L * exp (-d*t)) :
    ∃ E : ℝ, 0 < E ∧ ∀ σ : SignedMeasure M, V.ShadowsWith.{w} σ C A a α →
      LandsWith.{v} T σ E A a c ξ 2 := by
  let _ := h.finite
  have hm := V.phase_invariant.1
  obtain ⟨b,_⟩ := nonempty_of_measure_ne_zero (h.nonzero hm)
  have hK := (h.regular b).constant
  let ν := (m univ)⁻¹ • m
  let I := ∫ b, exp (c * U.delay b) ∂ν
  let E := max (max (C+P*C) (C+(A+a)/d)) (max (C*m.real univ*K) I)
  have h₁ : C+P*C ≤ E := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : C+(A+a)/d ≤ E := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : C*m.real univ*K ≤ E := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : I ≤ E := (le_max_right _ _).trans (le_max_right _ _)
  have hCE : C ≤ E := (le_add_of_nonneg_right (by positivity)).trans h₁
  have hE := hC.trans_le hCE
  refine ⟨E,hE,fun σ hs => ⟨hE,hA,ha,h.positive,(h.regular b).exponent,
    by norm_num,?_⟩⟩
  intro δ hδ hδ'
  obtain ⟨D⟩ := hs δ hδ hδ'
  have hp : 1 ≤ δ ^ (-A) := by
    rw [rpow_def_of_pos hδ,one_le_exp_iff]
    exact mul_nonneg_of_nonpos_of_nonpos (log_nonpos hδ.le hδ') (neg_nonpos.mpr hA.le)
  have he : E ≤ E * δ ^ (-A) := le_mul_of_one_le_right hE.le hp
  refine ⟨{
    Label := B
    m := ν
    mass := by simp [ν,ENNReal.inv_mul_cancel (h.nonzero hm) (measure_ne_top m univ)]
    U := U.scale (D.meanMass * m.real univ)
    regular := fun z => (h.regular z).scale ?_ (hE.trans_le he)
    finite := h.delay.smul_measure (ENNReal.inv_ne_top.mpr (h.nonzero hm))
    delay := h₄.trans he
    estimate := ?_ }⟩
  · rw [abs_mul,abs_of_nonneg measureReal_nonneg]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right D.meanMass_bound measureReal_nonneg) hK.le) ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h₃ (by positivity))
  intro L g hg t ht
  have hl : 0 ≤ log (1/δ) := log_nonneg ((le_div_iff₀ hδ).mpr (by simpa using hδ'))
  have ht' : (C+(A+a)/d)*log (1/δ)+C ≤ t :=
    (add_le_add (mul_le_mul_of_nonneg_right h₂ hl) hCE).trans ht
  rw [h.normalized hm D.meanMass hg ((by positivity : 0 ≤ E*log (1/δ)+E).trans ht)]
  exact (D.replace hC hA ha hδ hδ' hP hd hr hg ht').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hg.constant)) (by positivity))

variable {Z : Set X} {C₀ c₀ γ D β α₀ : ℝ} (V)

/-- Corollary 10.3 (Signed shadowing implies approximate landing).
All landing constants depend only on the structure, the
unstable exponent and the three shadowing constants. The
shadowing labels may inhabit a separate universe. -/
theorem shadow_landing (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H C₀ c₀ γ D β α₀)
    (ht : T.ExponentialTail) (hα : 0 < α) (hC : 0 < C) (hA : 0 < A) (ha : 0 < a) :
    ∃ E c ξ : ℝ, 0 < E ∧ 0 < c ∧ 0 < ξ ∧
      ∀ σ : SignedMeasure M, V.ShadowsWith.{w} σ C A a α → LandsWith.{v} T σ E A a c ξ 2 := by
  have hz := T.distortion.exponent
  obtain ⟨P,d,hP,hd,hr⟩ := V.unstable_rate H hD ht hα
  obtain ⟨F,c,J,_,hc,_,hu⟩ := V.unstable_representations ht
    (show 0 < T.ζ*1/2 by positivity) (by simp)
  obtain ⟨hx,_,hb⟩ := V.density_bounds zero_lt_one le_rfl hu
  obtain ⟨U,hU⟩ := hb.invariant V hc
  obtain ⟨E,hE,h⟩ := shadow_parameters.{w} hU hC hA ha hP hd hr
  exact ⟨E,c,_,hE,hc,hx,h⟩

end Flows.Framework.YoungStructure.Realization
