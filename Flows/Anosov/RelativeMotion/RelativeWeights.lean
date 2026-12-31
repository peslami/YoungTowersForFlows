module

public import Flows.Anosov.RelativeMotion.RelativeNorm

/-! # Finite and limiting relative lengths -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {s : Finset (Box A)} {U : Box A} {I J : Set ℝ} {l : ℝ → ℝ → ℝ}
    {x y z v r D B q m H η : ℝ} {g : ℕ → ℝ → ℝ} {n i : ℕ}
    {R : Slice U n r} {S : Itinerary A n}

/-- Coordinate formula.
Write the finite length as a normalized difference of stable coordinates. -/
theorem ell_finite (h : Passage.Regular g J n m H η) (ho : OrdConnected J)
    (hi : i ≤ n) (hz : z ∈ J) (hv : v ∈ J) (y : ℝ) :
    ell (rho g i y) z v = (coord g i v - coord g i z) / deriv (coord g i) y := by
  have hs := ho.uIcc_subset hz hv
  have hd := intervalIntegral.integral_deriv_eq_sub
    (fun w hw => (h.derivative hi (hs hw)).1)
    ((continuous_derivative h hi).mono hs).intervalIntegrable
  unfold ell rho
  rw [intervalIntegral.integral_div,hd]

/-- Limiting density.
Use the uniform bounds for the limiting ratio. -/
theorem Limit.weight (h : Limit s U I J y r D B q l)
    (ho : OrdConnected J) (hx : x ∈ I) : Weight J D (l x) :=
  ⟨ho,h.continuous x hx,h.range x hx⟩

/-- Finite density.
Use the signed ratio at the chosen depth. -/
theorem Limit.finite_weight (h : Limit s U I J y r D B q l)
    (ho : OrdConnected J) (hx : x ∈ I) (hS : R.Tracks s S) (hx' : x ∈ R.I)
    (hJ : J ⊆ R.J) (hg : Passage.Regular S.g J n m H η) (hi : i ≤ n) :
    Weight J D (rho S.g i y) :=
  ⟨ho,continuous_ratio hg hi y,
    fun z hz => (h.finite x hx n R S hS hx' hJ i hi z hz).1⟩

/-- Convergence of lengths.
Include the length of the test interval in the geometric error. -/
theorem Limit.lengths (h : Limit s U I J y r D B q l)
    (ho : OrdConnected J) (hx : x ∈ I) (hS : R.Tracks s S) (hx' : x ∈ R.I)
    (hJ : J ⊆ R.J) (hg : Passage.Regular S.g J n m H η) (hi : i ≤ n)
    (hz : z ∈ J) (hv : v ∈ J) :
    dist (ell (rho S.g i y) z v) (ell (l x) z v) ≤ B*q^i * |v-z| :=
  ell_difference ho hz hv (continuous_ratio hg hi y) (h.continuous x hx)
    (fun w hw => (h.finite x hx n R S hS hx' hJ i hi w hw).2)

end Flows.Anosov.Relative
