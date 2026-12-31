import Flows.Billiards3D.Towers.JoinInduced

/-! # The two induced maps are inverse on the returning set -/

open Set MeasureTheory Filter
noncomputable section
namespace Flows.Billiards3D.Section.Visit

variable {X : Type} {f g : X → X} {E S : Set X}

/-- Moving back from a fixed iterate.
Only the identities on the invariant domain are needed. -/
theorem retrace (hs : MapsTo f S S) (hg : LeftInvOn g f S) {x : X} (hx : x ∈ S)
    {m n : ℕ} (h : m ≤ n) : g^[m] (f^[n] x) = f^[n-m] x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih (by omega),
      show n-m = n-(m+1)+1 by omega,Function.iterate_succ_apply']
    exact hg ((hs.iterate _) hx)

/-- Reversal of a first-return segment. -/
theorem reverse (hs : MapsTo f S S) (hg : LeftInvOn g f S) {x : X} (hx : x ∈ S)
    (he : x ∈ E) (h : 1 ≤ first f E x) :
    first g E (induced f E x) = first f E x ∧ induced g E (induced f E x) = x := by
  let n := first f E x
  have hh : g^[n] (induced f E x) = x := by
    rw [induced,retrace hs hg hx (show n ≤ first f E x by exact le_rfl)]
    simp [n]
  have hi : first g E (induced f E x) = n := by
    refine (first_eq h).mpr ⟨hh.symm ▸ he,?_⟩
    intro i hi hi'
    rw [induced,retrace hs hg hx hi'.le]
    exact ((first_eq h).mp rfl).2 _ (by omega) (by omega)
  exact ⟨hi,by rw [induced,hi]; exact hh⟩

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Reversed ae. -/
theorem reversed_ae (hf : MeasurePreserving f μ μ) (he : MeasurableSet E)
    (h : E ⊆ S) (hs : MapsTo f S S) (hg : LeftInvOn g f S) :
    ∀ᵐ x ∂μ.restrict E, induced g E (induced f E x) = x := by
  filter_upwards [ae_restrict_mem he,ae_restrict_of_ae (first_positive hf he)] with x hx hp
  exact (reverse hs hg (h hx) hx (hp hx)).2

end Flows.Billiards3D.Section.Visit
