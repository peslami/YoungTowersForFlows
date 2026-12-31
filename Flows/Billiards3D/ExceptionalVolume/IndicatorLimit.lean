import Flows.Billiards3D.ExceptionalVolume.IndicatorRadial

/-! # Uniform exceptional volume reduced to vanishing of the actual tests -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {α K h k M ε : ℝ} {ι : Type*}
local notation "X" => E3 × E3
local notation "m" => T.muFlat (offset T)
variable {A : ℝ → Finset ι → (ι → Set (X)) → Prop} {n₀ : ℕ}

/-- Test both the physical near contact on the selected signed flight
and the original membership after undoing the change of origin. -/
def rescaledRejection (T : Table) (α K ε : ℝ) (N : ℕ) (j : ℕ × Bool)
    (i : Fin T.k) (b : Label T) (h : ℝ) (I : Finset ι) (Q : ι → Set (X)) : Set (X) :=
  let s := K*h*scale α j.1
  let U := exceptional (T.muFlat (offset T)) I Q (earlyBad T α (K*h) N) (ε/2)
  Radial.line b s ⁻¹' testedLines T i b s (undoFlight T j.2 j.1 ⁻¹' U)

/-- The cutoff N is fixed before the sequence is chosen. No uniform
assumption on the geometry of iterated tangency sheets is used. -/
theorem exceptional_of_vanishing (hT : T.FiniteHorizon) (ha : 0 < α) (hk : 0 < K)
    (he : 0 < ε) (hm : 0 ≤ M)
    (hc : ∀ h I Q, A h I Q →
      (∀ i ∈ I, MeasurableSet (Q i)) ∧ BoundedOverlap I Q M ∧ (∀ i ∈ I, IsPeriodic (Q i)))
    (hv : ∀ N ≥ n₀, ∀ j ∈ signedIndices N,
      ∀ (h : ℕ → ℝ) (S : ℕ → Finset ι) (W : ℕ → ι → Set (X)),
        Tendsto h atTop (𝓝[>] (0:ℝ)) → (∀ n, 0 < h n) → (∀ n, A (h n) (S n) (W n)) →
        ∀ i : Fin T.k, ∀ b : Label T, ∀ᵐ z ∂Radial.base, ∀ᶠ n in atTop,
          z ∉ rescaledRejection T α K ε N j i b (h n) (S n) (W n)) :
    UniformSmall A fun h I Q => (m).real (exceptional m I Q (rejected T α (K*h)) ε) := by
  refine exceptional_of_moved (n₀ := n₀) hT ha hk he hm (Eventually.of_forall hc) ?_
  intro N hN j hj
  let U := fun h (I : Finset ι) (Q : ι → Set (X)) => undoFlight T j.2 j.1 ⁻¹'
    (exceptional m I Q (earlyBad T α (K*h) N) (ε/2))
  have hu : ∀ h I Q, A h I Q → MeasurableSet (U h I Q) := fun h I Q hq =>
    (measurable_exceptional (hc _ _ _ hq).1).preimage (undo_meas _ _ _)
  have eq (h : ℝ) : K*h*scale α j.1 = K*scale α j.1*h := mul_right_comm _ _ _
  simp only [movedEarly,eq]
  apply uniform_radial hT (mul_pos hk (scale_pos α j.1)) hu
  intro h S W ht hp hw i b
  simpa only [rescaledRejection,eq,mem_preimage,U] using hv N hN j hj h S W ht hp hw i b

end Flows.Billiards3D.Section.Polygon
end
