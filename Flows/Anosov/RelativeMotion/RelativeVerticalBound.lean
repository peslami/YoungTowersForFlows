module

public import Flows.Anosov.RelativeMotion.RelativeSumBound

/-! # Stable coefficient estimates -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {n : ℕ} {P : Parameters A} {R : Slice U n P.r}
    {S : Itinerary A n} {x y a b c d z G l : ℝ} {J : Set ℝ} {w : ℝ → ℝ} {j : ℕ → ℝ}

/-- Direct and subtracted vertical bounds.
Use the sum with geometric factors for the subtracted terms. -/
theorem AtReference.vertical_bound (h : AtReference P R S x y J w j G)
    (hw : Reached (P := P) R S c d l) (ho : OrdConnected R.I)
    (ha : a ∈ R.I) (hb : b ∈ R.I) (hz : z ∈ J) :
    let E := P.sumBound G l * ((d-c) * dist (coord S.f n b) (coord S.f n a)^P.α)
    let Y := ∑ i ∈ Finset.range (n+1), P.q^i*j i
    let Q := fun v => vertical U b v - vertical U a v
    |Q z| ≤ E * (∑ i ∈ Finset.range (n+1), j i) ∧
    |Q z - rho S.g n y z * Q y| ≤ E * Y ∧
    |Q z - w z * Q y| ≤ E * Y := by
  dsimp only
  obtain ⟨hf,hg⟩ := P.regular h.tracked
  have ht := P.times n S h.tracked.2.1
  have hab := ho.uIcc_subset ha hb
  obtain ⟨h₁,h₂,h₃⟩ := h.integrated hab hz (I := Finset.range n)
    (fun _ hi => Finset.mem_range.mp hi)
  have hd {t : ℝ} := h.discount hw ha hb hz (t := t)
  have hk (i : ℕ) : 0 ≤ P.q^i*j i := mul_nonneg (pow_nonneg P.positive.le _) (h.positive i).le
  constructor
  · rw [difference_eq h.tracked hf hg ht ho ha hb (h.inside hz)]
    exact h.combine hw hab (fun i => (h.positive i).le) h₁
      (h.direct hw ha hb hz) (le_max_left _ _)
  have hh := subtract_eq h.tracked hf hg ht ho ha hb (h.inside hz) (h.inside h.stable)
  constructor
  · rw [hh]
    exact h.combine hw hab hk h₂ (hd (t := rho S.g n y z)
      (by rw [dist_self]; exact mul_nonneg P.error (pow_nonneg P.positive.le _))) (le_max_right _ _)
  rw [hh]
  exact h.combine hw hab hk h₃ (hd (h.ratios n le_rfl z hz).2) (le_max_right _ _)

end Flows.Anosov.Relative
