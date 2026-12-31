import Flows.Billiards3D.Fronts.FrontHolderWeight

/-! # Hölder estimates for a single front -/

open Billiard3D MeasureTheory Set Filter Metric Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion FlightLayer
variable {T : Table} {h : T.FiniteHorizon} {d g : Phase T → ℝ} {δ α L : ℝ}

variable {P : Params} {ℓ : StdPair} {f : E3 × E3 → ℝ} {K N A c t : ℝ}

/-- Exponential estimate for Hölder observations.
The exponent of the observation enters only through the decay rate. -/
theorem FrontTests.holder (hw : FrontTests h P K A c) (hA : 1 ≤ A) (hc : 0 < c) :
    ∃ B > 0, ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ ℓ : StdPair, Starts T P ℓ → Lip K ℓ →
      ∀ (f : E3 × E3 → ℝ) (N : ℝ), HolderControl (fun x : ℓ.leaf => f x) P.γ N →
      ∀ (g : Phase T → ℝ) (L : ℝ), HolderControl g α L → ∀ t : ℝ, 0 ≤ t →
      |(∫ x, f x * g (observeAt h t x) ∂ℓ.meas) - (∫ x, f x ∂ℓ.meas)*(∫ p, g p ∂vol h)| ≤
        B*(1+ℓ.bdry)*exp (-(α*c/2)*t)*N*L := by
  obtain ⟨B,hB,hb⟩ := holder_test (X := E3 × E3) h
  refine ⟨B*A,by positivity,?_⟩
  intro α ha ha' ℓ hs hl f N hf g L hg t ht
  have hR := one_le_mul_of_one_le_of_one_le hA
    (le_add_of_nonneg_right hs.pre.std.toIsGenStdPair.bdry_nonneg)
  have hunit : HolderControl (fun _ : ℓ.leaf => (1:ℝ)) P.γ 1 :=
    ⟨zero_le_one,by simp,fun x y => by simp; positivity⟩
  have h₁ := hw ℓ hs hl (fun _ => 1) 1 hunit t ht
  rw [one_mul] at h₁
  obtain ⟨hn,hm,hN⟩ := hs.weight hf
  exact (hb hR hc ht (hw ℓ hs hl f N hf t ht) h₁ hn ((flow h).time t |>.comp (project_meas h))
    hm hf.nonneg hN ha ha' hg).trans_eq (by ring)
end Flows.Billiards3D.Front
