module

public import Flows.Framework.Mixing.ShadowRate

/-! # Delayed densities at a fixed approximation scale

For each label integrate the signed density against the
invariant measure. Increasing the lower time threshold
controls the cost of replacing the delayed observations by
these integrals times the invariant mean of the test. -/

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
variable {C A a α δ P d t θ L : ℝ} {σ : SignedMeasure M} {g : M → ℝ}

/-- Shadowing at one scale.
The label measure has mass one and the family is fixed
before the choice of test and observation time. -/
structure ShadowApprox (V : T.Realization) (σ : SignedMeasure M) (C A a α δ : ℝ) where
  Label : Type w
  [space : MeasurableSpace Label]
  m : Measure Label
  mass : m univ = 1
  f : Label → M → ℝ
  density : Measurable (uncurry f)
  regular : ∀ b, V.UnstableRegular (f b) (C*δ^(-A)) α
  delay : Label → ℝ
  clock : Measurable delay
  times : ∀ b, delay b ∈ Icc 0 (C*log (1/δ)+C)
  estimate : ∀ L g, FlowTest ψ L g → ∀ t : ℝ, C*log (1/δ)+C ≤ t →
    |signedTest σ (g ∘ ψ.act t) -
      ∫ b, ∫ p, f b p * g (ψ.act (t-delay b) p) ∂V.phaseMeasure ∂m| ≤ C*L*δ^a

attribute [instance] ShadowApprox.space

/-- Signed shadowing.
The labels, densities and delays may change with the scale. -/
def ShadowsWith (V : T.Realization) (σ : SignedMeasure M) (C A a α : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Nonempty (ShadowApprox.{w} V σ C A a α δ)

/-- Time left after the delay.
The additional time pays for the density bound and the
required power of the approximation scale. -/
theorem shadow_threshold (hA : 0 < A) (ha : 0 < a) (hd : 0 < d)
    (hδ : 0 < δ) (hs : δ ≤ 1) (hθ : θ ≤ C*log (1/δ)+C)
    (ht : (C+(A+a)/d)*log (1/δ)+C ≤ t) :
    0 ≤ t-θ ∧ δ^(-A) * exp (-d*(t-θ)) ≤ δ^a := by
  have hl : 0 ≤ log (1/δ) := log_nonneg ((le_div_iff₀ hδ).mpr (by simpa using hs))
  have he : (A+a)/d * log (1/δ) ≤ t-θ := by linarith
  refine ⟨(mul_nonneg (by positivity) hl).trans he,?_⟩
  rw [rpow_def_of_pos hδ,rpow_def_of_pos hδ,← exp_add,exp_le_exp]
  rw [one_div,log_inv,div_mul_eq_mul_div,div_le_iff₀ hd] at he
  linarith

namespace ShadowApprox
variable (D : ShadowApprox.{w} V σ C A a α δ)

/-- Averaged mass.
Integrate first in phase space and then in the label. -/
def meanMass := ∫ b, ∫ p, D.f b p ∂V.phaseMeasure ∂D.m

/-- Size of the averaged mass.
Both measures have mass one. -/
theorem meanMass_bound : |D.meanMass| ≤ C*δ^(-A) := by
  have h (b) : ‖∫ p, D.f b p ∂V.phaseMeasure‖ ≤ C*δ^(-A) :=
    mean_bound V.phase_invariant.1 (fun p => (Real.norm_eq_abs _).le.trans ((D.regular b).bound p))
  exact (Real.norm_eq_abs _).symm.le.trans (mean_bound D.mass h)

/-- Integrals over the labels.
Joint measurability and the uniform density bound suffice
even when the height delays vary with the labels. -/
theorem label_integrals (hg : FlowTest ψ L g) (t : ℝ) :
    Integrable (fun b => ∫ p, D.f b p ∂V.phaseMeasure) D.m ∧
    Integrable (fun b => ∫ p, D.f b p * g (ψ.act (t-D.delay b) p) ∂V.phaseMeasure) D.m := by
  let _ := T.phase_borel
  let _ : IsFiniteMeasure D.m := ⟨D.mass.trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure V.phaseMeasure := ⟨V.phase_invariant.1.trans_lt ENNReal.one_lt_top⟩
  have hi : Integrable (uncurry D.f) (D.m.prod V.phaseMeasure) :=
    (integrable_const (C*δ^(-A))).mono' D.density.aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans ((D.regular z.1).bound z.2))
  have hm : Measurable (fun z : D.Label × M => g (ψ.act (t-D.delay z.1) z.2)) :=
    hg.measurable.comp (ψ.measurable.comp
      ((measurable_const.sub (D.clock.comp measurable_fst)).prodMk measurable_snd))
  exact ⟨hi.integral_prod_left,(hi.mul_bdd hm.aestronglyMeasurable
    (ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans (hg.bound _))).integral_prod_left⟩

/-- Replacement by the invariant mean.
Use the correlation bound with the same constants for all
labels and integrate the error over their normalized measure. -/
theorem replace (hC : 0 < C) (hA : 0 < A) (ha : 0 < a)
    (hδ : 0 < δ) (hs : δ ≤ 1) (hP : 0 < P) (hd : 0 < d)
    (hr : ∀ {f : M → ℝ} {K : ℝ}, V.UnstableRegular f K α →
      ∀ {g : M → ℝ} {L : ℝ}, HolderControl g 1 L → ∀ t : ℝ, 0 ≤ t →
        ‖correlation ψ V.phaseMeasure f g t‖ ≤ P * K * L * exp (-d*t))
    (hg : FlowTest ψ L g) (ht : (C+(A+a)/d)*log (1/δ)+C ≤ t) :
    |signedTest σ (g ∘ ψ.act t) - D.meanMass * (∫ p, g p ∂V.phaseMeasure)| ≤
      (C+P*C)*L*δ^a := by
  have hl := zero_le_one.trans hg.constant
  have ht' : C*log (1/δ)+C ≤ t := by
    have h : 0 ≤ log (1/δ) := log_nonneg ((le_div_iff₀ hδ).mpr (by simpa using hs))
    linarith [show 0 ≤ (A+a)/d * log (1/δ) by positivity]
  obtain ⟨hi,hj⟩ := D.label_integrals hg t
  rw [add_mul,add_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add (D.estimate L g hg t ht') ?_)
  rw [meanMass,← integral_mul_const,← integral_sub hj (hi.mul_const _),← Real.norm_eq_abs]
  apply mean_bound D.mass
  intro b
  obtain ⟨hb,he⟩ := shadow_threshold hA ha hd hδ hs (D.times b).2 ht
  refine (hr (D.regular b) hg.holder _ hb).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he
    (show 0 ≤ P*C*L by positivity))

end ShadowApprox
end Flows.Framework.YoungStructure.Realization
