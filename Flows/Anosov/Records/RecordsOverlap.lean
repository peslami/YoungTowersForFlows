module

public import Flows.Anosov.Records.RecordsWeighted

/-! # Controlling overlapping records -/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Flows.Anosov.Records
variable {X J : Type} {Q : J → Set X} {t : J → ℕ} {s : J → ℝ} {A c d θ a : ℝ}

/-- Overlap at one point.
Use distinct times for the records through a given label. -/
theorem overlap_at (x : X) (hA : 0 < A) (hc : 0 < c) (ha : 0 < a) (hd : 0 < d)
    (ht : 0 < θ) (hs : ∀ i, a*d ≤ s i)
    (hi : Set.InjOn t {i | x ∈ Q i})
    (hu : ∀ i, x ∈ Q i → ∀ j, x ∈ Q j → t i ≤ t j →
      s j ≤ A*exp (-(c*↑(t j-t i)))*s i)
    (S : Finset J) (hx : ∀ j ∈ S, x ∈ Q j) :
    (∑ j ∈ S, (d/s j)^θ) ≤ scaleBound A c θ * a^(-θ) := by
  have h : Function.Injective (fun i : S => t i) := by
    intro i j hij
    exact Subtype.ext (hi (hx i i.2) (hx j j.2) hij)
  have hh := (scale_sum (s := fun i : S => s i) h hA hc ha hd ht
    (fun i => hs i) (fun i j => hu i (hx i i.2) j (hx j j.2))).2
  rw [tsum_fintype] at hh
  rw [← Finset.sum_coe_sort]
  exact hh

/-- Scale separation on overlapping records.
Apply the same estimate at every label. -/
theorem overlap_scale (hA : 0 < A) (hc : 0 < c) (ha : 0 < a) (hd : 0 < d)
    (ht : 0 < θ) (hs : ∀ i, a*d ≤ s i)
    (hi : ∀ x, Set.InjOn t {i | x ∈ Q i})
    (hu : ∀ x, ∀ i, x ∈ Q i → ∀ j, x ∈ Q j → t i ≤ t j →
      s j ≤ A*exp (-(c*↑(t j-t i)))*s i)
    (S : Finset J) (x : X) (hx : ∀ j ∈ S, x ∈ Q j) :
    (∑ j ∈ S, (d/s j)^θ) ≤ scaleBound A c θ * a^(-θ) :=
  overlap_at x hA hc ha hd ht hs (hi x) (hu x) S hx

end Flows.Anosov.Records
