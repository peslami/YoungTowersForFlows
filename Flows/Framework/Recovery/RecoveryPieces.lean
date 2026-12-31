module

public import Flows.Framework.Recovery.RecoveryRegroup

/-! # Localizing the mean and its successive differences -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework.Recovery
noncomputable section
variable {N k e : ℕ} {p : ℕ × ℕ} {A B C c q : ℝ}
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
open HeightPartition

/-- Localized height function.
Use the return count, including the initial returns, to set
the central radius of the partition. -/
def localized (B : ℝ) (N : ℕ) (F : ℕ → Z → ℝ → ℝ) (p : ℕ × ℕ) (y : Z) :=
  piece (B*((N : ℝ)+p.1)) p.2 * F p.1 y

/-- Integrated height size of a piece.
Integrate the height norm at a fixed return count and shell
against the past measure. -/
def pieceSize (μ : Measure Z) (B : ℝ) (N : ℕ) (F : ℕ → Z → ℝ → ℝ) (p : ℕ × ℕ) :=
  ∫ y, heightSize (localized B N F p y) ∂μ

/-- Localization contracts height size.
The absolute cutoff is at most one for every piece.
The estimate also supplies integrability over the past. -/
theorem localized_size (hB : 0 ≤ B) (N : ℕ) {F : ℕ → Z → ℝ → ℝ}
    (hm : ∀ j, Measurable (uncurry (F j)))
    (hf : ∀ j, ∀ᵐ y ∂μ, ∃ K, HeightBound (F j y) K)
    (hi : ∀ j, Integrable (fun y => heightSize (F j y)) μ) (p : ℕ × ℕ) :
    Integrable (fun y => heightSize (localized B N F p y)) μ ∧
      pieceSize μ B N F p ≤ ∫ y, heightSize (F p.1 y) ∂μ := by
  let R := B*((N : ℝ)+p.1)
  have hr : 0 ≤ R := by unfold R; positivity
  have hg := (smooth R p.2).continuous.measurable
  have hu (s : ℝ) : |piece R p.2 s| ≤ 1 := by
    obtain ⟨hl,hu⟩ := range_piece hr p.2 s
    rwa [abs_of_nonneg hl]
  have he : ∀ᵐ y ∂μ, heightSize (localized B N F p y) ≤ heightSize (F p.1 y) := by
    filter_upwards [hf p.1] with y hy
    obtain ⟨K,hk⟩ := hy
    have hmy : Measurable (F p.1 y) :=
      (hm p.1).comp (measurable_const.prodMk measurable_id)
    have ht := heightSize_shell hk hmy hg hu (b := 0) (fun s hs => absurd hs (abs_nonneg s).not_gt)
    simp only [heightTail,show {s : ℝ | 0 ≤ |s|} = univ by ext; simp,indicator_univ] at ht
    exact ht
  have hv : Measurable (uncurry (localized B N F p)) :=
    (hg.comp measurable_snd).mul (hm p.1)
  have hj := (hi p.1).mono' (measurable_heightSize hv).aestronglyMeasurable
    (he.mono fun y hy => by
      rw [Real.norm_of_nonneg (show 0 ≤ heightSize (localized B N F p y) from Real.sqrt_nonneg _)]
      exact hy)
  exact ⟨hj,integral_mono_ae hj (hi _) he⟩

end
end Flows.Framework.Recovery
