import Flows.Billiards3D.Towers.YoungVolume

/-! # Phase measure of the grouped billiard structure -/

open Billiard3D MeasureTheory Set Real Flows.Framework
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {hT : T.FiniteHorizon} {A : Block (periodic hT)}
    [MetricSpace A.I] {γ K δ : ℝ} {k : ℕ} {ι : Type}
open Filter Tower Past

/-- Identification by indicator integrals.
The total masses fix the common proportionality constant. -/
theorem equal_units {X : Type} [MeasurableSpace X] {μ ν : Measure X} {a : ℝ}
    (hμ : μ univ = 1) (hν : ν univ = 1)
    (h : ∀ g : X → ℝ, Measurable g → (∀ x, 0 ≤ g x) → (∀ x, |g x| ≤ 1) →
      (∫ x, g x ∂μ) = a * ∫ x, g x ∂ν) : μ = ν := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.one_lt_top⟩
  have hi (E : Set X) (he : MeasurableSet E) : μ.real E = a * ν.real E := by
    have hb (x : X) : E.indicator (fun _ => (1:ℝ)) x ∈ Icc (0:ℝ) 1 := by
      by_cases hx : x ∈ E <;> simp [hx]
    have hh := h (E.indicator (1 : X → ℝ)) (measurable_one.indicator he)
      (fun x => (hb x).1) (fun x => (abs_of_nonneg (hb x).1).trans_le (hb x).2)
    rwa [integral_indicator_one he,integral_indicator_one he] at hh
  have ha := hi univ MeasurableSet.univ
  rw [measureReal_def,hμ,measureReal_def,hν,ENNReal.toReal_one,mul_one] at ha
  ext E he
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  simpa only [← ha,one_mul,measureReal_def] using hi E he

namespace Branches
variable [MetricSpace A.J] (P : Branches A (periodicSteps hT) ι γ k)
    [MeasurableSpace ι] [BorelSpace A.I] [SecondCountableTopology A.I]
    {H : A.I × A.J → ℝ} {L a b c U : ℝ} {u : A.I} {v : A.J} {m : ℕ}

/-- Liouville measure for every realization.
Both normalizations are preserved and the rectangle identities are
retained along with the equality of phase measures. -/
theorem volume (D : Control T) (h₁ : A.Q1 H K) (h₂ : A.Q2 δ L) (h₃ : A.Spaced k)
    (h₄ : A.Q4 a b K) (ha : 0 < a) (hb : 0 < b) (h₈ : A.Q8 (flow hT) c K)
    (h : P.Realized u v U H m) :
    let B := P.data u v U
    ∃ Y : YoungStructure (flow hT) A.first.support A.J (Fin m → ι),
      Y.ExponentialTail ∧ Y.B = B.block P.F m ∧ Y.b = A.base v ∧ Y.u = A.source u U ∧
      Y.F = P.F^[m] ∧ Y.A = blockStrip P.F P.strip m ∧ Y.ν = Support.core A.first ∧ Y.ζ = 1 ∧
      Y.q = blockWeight B (RectangleLaw.weight B A.second (H ∘ A.includePair)) m ∧
      ∀ V : Y.Realization, MeasurePreserving (fun p => (p.1,V.π p.2)) V.E.m (A.retained H) ∧
        V.phaseMeasure = vol hT := by
  obtain ⟨Y,ht,hB,hbase,hu,hF,hA,hν,hζ,hq,_,hV⟩ := h
  intro B
  refine ⟨Y,ht,hB,hbase,hu,hF,hA,hν,hζ,hq,fun V => ⟨(hV V).1,?_⟩⟩
  refine equal_units (a := (∫ x, B.timeS x ∂Support.core A.first)⁻¹ *
    ((flat (periodic hT) A.Q)⁻¹ * ENNReal.ofReal (Volume.meanTime T)).toReal)
    V.phase_invariant.1 (vol_unit hT) ?_
  intro g hg hp hg'
  rw [(hV V).2 g 1 hg hg',mul_assoc]
  exact congrArg (_ * ·) (Block.signed_volume D h₁ h₂ h₃ h₄ ha hb h₈ u v hg hp hg')

end Branches
end Flows.Billiards3D.Section
