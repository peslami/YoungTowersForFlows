module

public import Flows.Framework.Suspension.SignedRectangle

/-! # Common constants for the rectangle construction

The estimates for the grouped clocks can have their own constants.
Enlarge the contraction factor and the multiplicative bound to
accommodate all the inequalities simultaneously.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
open Topology
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace ι] {ψ : BorelFlow M}

omit [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y] in
/-- Enlarging the time estimates. Only the stable
estimate involves a power of the contraction factor. -/
theorem TimeEstimates.enlarge {b u : X × Y → M} {P : PartialReturn X}
    {r s ζ L C : ℝ} (h : TimeEstimates ψ b u P r ζ L) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hl : L ≤ C) (hc : 0 ≤ C) : TimeEstimates ψ b u P s ζ C where
  stable g hg x y v t ht := (h.stable g hg x y v t ht).trans
    (mul_le_mul hl (pow_le_pow_left₀ hr hrs _) (pow_nonneg hr _) hc)
  unstable g hg x z y t ht := (h.unstable g hg x z y t ht).trans
    (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg dist_nonneg _))
  shift g hg x y t a ha := (h.shift g hg x y t a ha).trans
    (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg (abs_nonneg _) _))

/-- Bounds from the grouped clocks. A positive
lower bound is imposed only after the specified number of returns. -/
noncomputable def BlockData.rectangleBounds (D : BlockData ψ X Y ι)
    {k : ℕ} (hk : 0 < k) {c r L : ℝ} (hc : 0 < c)
    (hs : ∀ x ∈ ⋃ w, blockStrip D.F D.A k w, c ≤ elapsed D.F D.B.timeS k x)
    (hu : ∀ w : Fin k → ι, ∀ y, c ≤ D.B.wordTime (List.ofFn w) y)
    (hr : 0 < r) (hr' : r < 1)
    (ht : TimeEstimates ψ D.b D.u
      ⟨D.F^[k],elapsed D.F D.B.timeS k,⋃ w, blockStrip D.F D.A k w,c,hc,hs⟩ r D.ζ L) :
    D.Bounds k where
  c := c
  positive := hc
  lower := hs
  lowerU := hu
  rate := max r (D.lam ^ k)
  dominates := le_max_right _ _
  strict := max_lt hr' (pow_lt_one₀ D.distortion.factor.le D.distortion.strict hk.ne')
  L := max (max 1 L) (max D.C (distortionBound D.lam D.ζ D.C))
  constant := (le_max_left _ _).trans (le_max_left _ _)
  regular := (le_max_left _ _).trans (le_max_right _ _)
  distortion := (le_max_right _ _).trans (le_max_right _ _)
  estimates := ht.enlarge hr.le (le_max_left _ _) ((le_max_right _ _).trans (le_max_left _ _))
    (zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _)))

end Flows.Framework
