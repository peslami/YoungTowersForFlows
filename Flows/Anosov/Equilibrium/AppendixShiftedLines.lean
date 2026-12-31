module

public import Flows.Anosov.Equilibrium.AppendixLabelTransport

/-! # Arclength on a translated strong unstable plaque -/

@[expose] public section
open Set Real MeasureTheory Function Flows.Framework
noncomputable section
namespace Flows.Anosov.Flow
open Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a R : ℝ} {U : Passage.Box A} {y : ℝ}

/-- Adapted tracking.
Use both oriented multiplier bounds at the same contraction rate. -/
theorem adapted_tracking (U : Passage.Box A)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ p, A.backward.un (-t) p ≤ exp (-a*t)) :
    let H := outer_origin U
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ labels U, ∀ y ∈ labels U,
      A.Tracks (H.oU x 0) (H.oU x y) (-H.D x y) a R ∧
      A.backward.Tracks (H.oU 0 y) (H.oU x y) 0 a R := by
  apply outer_tracking_rate U one_pos
  intro t ht
  rw [one_mul]
  refine ⟨⟨(exp_pos _).le,?_⟩,⟨(exp_pos _).le,?_⟩⟩
  · intro x v hv
    have h := A.backward.factor_spec A.backward.unstable_line (-t) x v hv
    change A.len (A.act (- -t) x) (A.push (- -t) x v) =
      A.backward.un (-t) x * A.len x v at h
    rw [neg_neg] at h
    exact h.trans_le (mul_le_mul_of_nonneg_right (hs _ ht _) (A.len_nonneg _ _))
  intro x v hv
  exact (A.factor_spec A.unstable_line (-t) x v hv).trans_le
    (mul_le_mul_of_nonneg_right (hu _ ht _) (A.len_nonneg _ _))

/-- Fixed translation of the target.
Keep a uniform tracking bound when only the target plaque advances. -/
theorem shifted_tracking (A : Flow M) (a : ℝ) (hR : 0 ≤ R) (t : ℝ) :
    ∃ S ≥ 0, ∀ p q σ, A.Tracks p q σ a R → A.Tracks p (A.act t q) (σ+t) a S := by
  obtain ⟨L,hL,hl⟩ := Records.bounded_times A |t|
  refine ⟨L*R,mul_nonneg hL.le hR,?_⟩
  intro p q σ h b hb
  have k := (hl t le_rfl _ _).trans (mul_le_mul_of_nonneg_left (h b hb) hL.le)
  simp only [A.add] at k ⊢
  rw [add_comm b t,show b+(σ+t) = t+(b+σ) by ring,mul_assoc]
  exact k

/-- Arclength lift at every time.
First extend the horizontal arc, then translate the complete line. -/
theorem shifted_line (hy : y ∈ labels U)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t)) (t : ℝ) :
    ∃ (D : LeafDistance A ℝ a) (p : ℝ → ℝ), D.UnitLine ∧ ContinuousOn p (labels U) ∧
      InjOn p (labels U) ∧ ∀ x ∈ labels U, D.point (p x) = A.act t ((outer_origin U).oU x y) := by
  obtain ⟨γ,p,hγ,hg,hp,hj,he⟩ := horizontal_line hy
  let D := hγ.intrinsic hg hu
  have hd : D.UnitLine := ⟨hγ,hg,fun _ _ _ => rfl⟩
  obtain ⟨E,hE,e,hh,_⟩ := translated_lines hu D hd t
  refine ⟨E,e ∘ p,hE,e.continuous.comp_continuousOn hp,e.injective.injOn.comp hj
    (mapsTo_univ _ _),fun x hx => ?_⟩
  exact (hh _).trans (congrArg (A.act t) (he x hx))

end Flows.Anosov.Flow
