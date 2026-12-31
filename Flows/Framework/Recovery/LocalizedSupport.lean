module

public import Flows.Framework.Recovery.LocalizedDecay

/-! # Support and Sobolev control at the assigned depth -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework.Recovery
noncomputable section
variable {N k e : ℕ} {p : ℕ × ℕ} {A B C c q : ℝ}
open HeightPartition
variable {Z : Type*} {F : ℕ → Z → ℝ → ℝ}

/-- Localized support.
The assigned depth bounds the support even for the initial
central term, which is placed at depth zero. -/
theorem Parameters.localized_support (h : Parameters C c A B) (hq : 1 ≤ q)
    (F : ℕ → Z → ℝ → ℝ) (p : ℕ × ℕ) (y : Z) (s : ℝ)
    (hs : (B*(A+1)+2)*(q+(place ⌈A*q⌉₊ p).1) ≤ |s|) :
    localized B ⌈A*q⌉₊ F p y s = 0 := by
  have hB := h.radius
  simp only [localized,Pi.mul_apply,outer (by positivity) p.2 ((h.support hq p).trans hs),zero_mul]

/-- Uniform localized Sobolev bound.
Fix the multiplier constant before the return number. No
derivative of the radius is involved in height differentiation. -/
theorem localized_sobolev :
    ∃ D : ℝ, 0 < D ∧ ∀ B : ℝ, 0 ≤ B → ∀ (N : ℕ) (F : ℕ → Z → ℝ → ℝ)
      (p : ℕ × ℕ) (y : Z) (hf : SobolevLine (F p.1 y)),
      ∃ h : SobolevLine (localized B N F p y), h.normH1 ≤ D*hf.normH1 := by
  obtain ⟨D,hd,he⟩ := SobolevLine.partition_bound
  refine ⟨D,hd,fun B hb N F p y hf => ?_⟩
  obtain ⟨h,_,_,hh⟩ := he (B*((N : ℝ)+p.1)) (by positivity) p.2 _ hf
  exact ⟨h,hh⟩

end
end Flows.Framework.Recovery
