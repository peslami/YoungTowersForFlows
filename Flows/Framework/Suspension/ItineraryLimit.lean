module

public import Flows.Framework.Suspension.RectangleItinerary

/-! # Recovery of the past coordinate

The past of the point before the last block of returns supplies an
exact starting coordinate for that block. The diameter estimate then
bounds the error from using any fixed starting coordinate.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.RectangleLaw
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {F : X → X} {A : ι → Set X}
    {R : X × Y → X × Y} {μ : Measure X} {ν : Measure Y} {m : Measure (X × Y)}
    {H : X × Y → ℝ} (D : RectangleLaw B F A R μ ν m H)
include D
variable [Countable ι] {S : X × Y → X × Y} {l : X → ι}

/-- One inverse step. Apply the branch formula at
the previous departure, where the strip label is known. -/
theorem previous_past (hs : MeasurePreserving S m m) (hr : ∀ᵐ p ∂m, R (S p) = p)
    (hl : ∀ᵐ x ∂μ, x ∈ A (l x)) :
    ∀ᵐ p ∂m, p.2 = B.stable (itinerary S l p 0) (S p).2 := by
  filter_upwards [hr,(D.fst.comp hs).quasiMeasurePreserving.ae hl,
    hs.quasiMeasurePreserving.ae (ae_all_iff.mpr D.branch)] with p hp hx hb
  exact congrArg Prod.snd (hp.symm.trans (hb _ hx))

/-- Finite past recovery. Use the actual past
coordinate before the block as the initial point. -/
theorem past_recovery (hs : MeasurePreserving S m m) (hr : ∀ᵐ p ∂m, R (S p) = p)
    (hl : ∀ᵐ x ∂μ, x ∈ A (l x)) (n : ℕ) :
    ∀ᵐ p ∂m, p.2 = B.prefix (pastWord (itinerary S l p) n) (S^[n] p).2 := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [D.previous_past hs hr hl,hs.quasiMeasurePreserving.ae ih] with p hp h
    have hw : pastWord (itinerary S l p) (n+1) =
        itinerary S l p 0 :: pastWord (itinerary S l (S p)) n := by
      unfold pastWord
      rw [List.ofFn_succ]
      rfl
    rw [hw,iterate_succ_apply]
    change p.2 = B.stable _ (B.prefix _ _)
    rw [← h]
    exact hp

variable [MetricSpace Y] {lam : ℝ}

/-- Geometric error. The bound holds for every
initial coordinate on one common set of full measure. -/
theorem past_error (hs : MeasurePreserving S m m) (hr : ∀ᵐ p ∂m, R (S p) = p)
    (hl : ∀ᵐ x ∂μ, x ∈ A (l x)) (hc : Past.StableContraction B lam) :
    ∀ᵐ p ∂m, ∀ y n, dist (B.prefix (pastWord (itinerary S l p) n) y) p.2 ≤ lam ^ n := by
  filter_upwards [ae_all_iff.mpr (D.past_recovery hs hr hl)] with p hp
  intro y n
  conv_lhs => rhs; rw [hp n]
  simpa [pastWord] using hc.bound (pastWord (itinerary S l p) n) y (S^[n] p).2

end Flows.Framework.RectangleLaw
