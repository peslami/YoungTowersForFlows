module

public import Flows.Framework.Towers.GroupedTimes
public import Flows.Framework.Sections.SectionIntegral

/-! # Signed returns and the grouped suspension

A single step can have negative time. Concatenate signed integrals
before using positivity of the grouped roof to form a suspension.
-/

@[expose] public section
open MeasureTheory Filter Set
namespace Flows.Framework.Tower
variable {P M : Type*} [MeasurableSpace P] [MeasurableSpace M] {ψ : BorelFlow M}
    {m : Measure P} {R : P → P} {r : P → ℝ} {b : P → M} {g : M → ℝ} {L : ℝ}

/-- Signed concatenation. The return identity need
only hold almost everywhere for the invariant measure. -/
theorem segment_elapsed (hR : MeasurePreserving R m m)
    (hs : ∀ᵐ p ∂m, ψ.act (r p) (b p) = b (R p))
    (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) (k : ℕ) :
    ∀ᵐ p ∂m, ψ.segment g (b p) (elapsed R r k p) =
      elapsed R (fun z => ψ.segment g (b z) (r z)) k p := by
  induction k with
  | zero => simp [elapsed,BorelFlow.segment]
  | succ k ih =>
    filter_upwards [hs,hR.quasiMeasurePreserving.ae ih] with p hp h
    rw [elapsed,ψ.segment_add hg hb,hp,h]
    rfl

/-- Grouped numerator. The integral of a signed
observable over a block gains the same factor as the mean time. -/
theorem integral_segment_elapsed (hR : MeasurePreserving R m m)
    (hs : ∀ᵐ p ∂m, ψ.act (r p) (b p) = b (R p))
    (hm : Measurable b) (hi : Integrable r m)
    (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) (k : ℕ) :
    (∫ p, ψ.segment g (b p) (elapsed R r k p) ∂m) =
      k * ∫ p, ψ.segment g (b p) (r p) ∂m := by
  exact (integral_congr_ae (segment_elapsed hR hs hg hb k)).trans
    (integral_elapsed hR (ψ.integrable_segment hg hb hm hi) k)

variable [IsFiniteMeasure m]

/-- Projection from the grouped roof. The right side
uses the original signed time. Only the block time is required to
be nonnegative. -/
theorem grouped_projection (hR : MeasurePreserving R m m)
    (hs : ∀ᵐ p ∂m, ψ.act (r p) (b p) = b (R p))
    (hm : Measurable b) (hr : Measurable r) (hi : Integrable r m)
    {k : ℕ} (hk : 0 < k) (hp : ∀ᵐ p ∂m, 0 ≤ elapsed R r k p)
    (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) :
    (∫ x, g x ∂(lift m (elapsed R r k)).map (fun z => ψ.act z.2 (b z.1))) =
      (∫ p, r p ∂m)⁻¹ * ∫ p, ψ.segment g (b p) (r p) ∂m := by
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [SectionMap.projected_integral (ψ := ψ) (measurable_elapsed hR.measurable hr k)
    hm (elapsed_integrable hR hi k) hp hg hb,integral_elapsed hR hi,
    integral_segment_elapsed hR hs hm hi hg hb,mul_inv_rev,mul_assoc,inv_mul_cancel_left₀ h]

end Flows.Framework.Tower
