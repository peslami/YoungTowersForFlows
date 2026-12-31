module

public import Flows.Framework.Recovery.GroupedIdentity

/-! # Sobolev representatives at every recovery label -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework.Recovery
noncomputable section
variable {N k e : ℕ} {p : ℕ × ℕ} {A B C c q : ℝ}
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {U : ℕ → Z → ℝ → ℝ}

/-- Empty Sobolev piece.
Use the zero representative at unused labels. -/
theorem zero_sobolev : ∃ h : SobolevLine 0, h.normH1 = 0 := by
  have he : deriv (0 : ℝ → ℝ) = 0 := by funext s; simp
  let h : SobolevLine 0 := ⟨0,EventuallyEq.rfl,fun a b =>
    (contDiff_const.contDiffOn.absolutelyContinuousOnInterval),MemLp.zero,
      by rw [he]; exact MemLp.zero⟩
  refine ⟨h,?_⟩
  simp [SobolevLine.normH1,h,he]

/-- Norm integrability at each label.
For an occupied label this follows from contraction by the cutoff. -/
theorem PieceData.grouped_integrable (h : PieceData μ U A B C c q) (k e : ℕ) :
    Integrable (fun y => heightSize (groupedHeight A B q U k e y)) μ := by
  unfold groupedHeight
  by_cases ha : (k,e) ∈ range (place ⌈A*q⌉₊)
  · obtain ⟨p,hp⟩ := ha
    have he := assigned ⌈A*q⌉₊ 0 (localized B ⌈A*q⌉₊ U) p
    rw [hp] at he
    rw [he]
    exact (h.section_bounds p).2.2.1
  rw [unused _ _ ha]
  simp [heightSize]

/-- Sobolev and support estimates after grouping.
Take a common full set for the countably many additional return
counts. Each assigned label then inherits the cutoff bounds. -/
theorem PieceData.grouped_sections (h : PieceData μ U A B C c q)
    {D L : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hd : ∀ B : ℝ, 0 ≤ B → ∀ (N : ℕ) (F : ℕ → Z → ℝ → ℝ)
      (p : ℕ × ℕ) (y : Z) (hf : SobolevLine (F p.1 y)),
      ∃ h : SobolevLine (localized B N F p y), h.normH1 ≤ D*hf.normH1)
    (hs : ∀ j, ∀ᵐ y ∂μ, ∃ hf : SobolevLine (U j y), hf.normH1 ≤ L*Real.exp (L*q)) :
    ∀ᵐ y ∂μ, ∀ k e, let f := groupedHeight A B q U k e y
      Measurable f ∧ (∀ s, (B*(A+1)+2)*(q+(k:ℝ)) ≤ |s| → f s = 0) ∧
      ∃ hf : SobolevLine f, hf.normH1 ≤ D*(L*Real.exp (L*q)) := by
  filter_upwards [ae_all_iff.mpr hs] with y hy
  intro k e
  dsimp only [groupedHeight]
  by_cases ha : (k,e) ∈ range (place ⌈A*q⌉₊)
  · obtain ⟨p,hp⟩ := ha
    have he := assigned ⌈A*q⌉₊ 0 (localized B ⌈A*q⌉₊ U) p
    rw [hp] at he
    rw [he]
    obtain ⟨hf,hf'⟩ := hy p.1
    obtain ⟨hg,hg'⟩ := hd _ h.params.radius.le ⌈A*q⌉₊ U p y hf
    have hu := h.params.localized_support h.scale U p y
    rw [hp] at hu
    exact ⟨(h.section_bounds p).2.1.comp (measurable_const.prodMk measurable_id),hu,
      hg,hg'.trans (mul_le_mul_of_nonneg_left hf' hD.le)⟩
  rw [unused _ _ ha]
  obtain ⟨hf,he⟩ := zero_sobolev
  exact ⟨measurable_const,fun _ _ => rfl,hf,he.trans_le (by positivity)⟩

end
end Flows.Framework.Recovery
