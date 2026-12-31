module

public import Flows.Anosov.RelativeMotion.RelativeDerivative

/-! # The change in the stable coefficient -/

@[expose] public section
open Set Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {n : ℕ} {S : Itinerary A n} {a b y z r m H K η : ℝ}
    {s : Finset (Box A)} {U : Box A} {R : Slice U n r}

/-- Terminal difference.
Compare the two terminal unstable labels at the same stable coordinate. -/
def difference (S : Itinerary A n) (i : ℕ) (a b z : ℝ) :=
  vertical (S.W i) (coord S.f i b) (coord S.g i z) -
    vertical (S.W i) (coord S.f i a) (coord S.g i z)

/-- Difference formula.
Include the signed terminal stable derivative. -/
theorem difference_eq (hS : R.Tracks s S)
    (hf : Passage.Regular S.f R.I n m H η) (hg : Passage.Regular S.g R.J n m H η)
    (ht : ∀ i < n, TimeEstimate η K (S.a i) (S.realized i)) (ho : OrdConnected R.I)
    (ha : a ∈ R.I) (hb : b ∈ R.I) (hz : z ∈ R.J) :
    vertical U b z - vertical U a z =
      (∫ u in a..b, ∑ i ∈ Finset.range n, term S i u z) +
        deriv (coord S.g n) z * difference S n a b z := by
  rw [transport hS hg le_rfl hb hz,transport hS hg le_rfl ha hz,
    sum_integral hS hf ht ho ha hb hz]
  unfold pulled difference
  ring

/-- Integrability of the sum.
Use continuity on the interval of integration. -/
theorem terms_integrable (hS : R.Tracks s S) (hf : Passage.Regular S.f R.I n m H η)
    (ht : ∀ i < n, TimeEstimate η K (S.a i) (S.realized i)) (ho : OrdConnected R.I)
    (ha : a ∈ R.I) (hb : b ∈ R.I) (hz : z ∈ R.J) :
    IntervalIntegrable (fun u => ∑ i ∈ Finset.range n, term S i u z) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_finsetSum
  intro i hi
  exact (term_continuous hS hf (Finset.mem_range.mp hi) (ht i (Finset.mem_range.mp hi)) hz).mono
    (ho.uIcc_subset ha hb)

/-- Subtracted difference.
Move an arbitrary fixed multiple under the integral. -/
theorem subtract_eq (hS : R.Tracks s S)
    (hf : Passage.Regular S.f R.I n m H η) (hg : Passage.Regular S.g R.J n m H η)
    (ht : ∀ i < n, TimeEstimate η K (S.a i) (S.realized i)) (ho : OrdConnected R.I)
    (ha : a ∈ R.I) (hb : b ∈ R.I) (hz : z ∈ R.J) (hy : y ∈ R.J) (c : ℝ) :
    vertical U b z - vertical U a z - c * (vertical U b y - vertical U a y) =
      (∫ u in a..b, ∑ i ∈ Finset.range n, (term S i u z - c*term S i u y)) +
        (deriv (coord S.g n) z * difference S n a b z -
          c * (deriv (coord S.g n) y * difference S n a b y)) := by
  simp_rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [difference_eq hS hf hg ht ho ha hb hz,difference_eq hS hf hg ht ho ha hb hy,
    intervalIntegral.integral_sub (terms_integrable hS hf ht ho ha hb hz)
      ((terms_integrable hS hf ht ho ha hb hy).const_mul c),
    intervalIntegral.integral_const_mul]
  ring

/-- Terminal cancellation.
Use the terminal ratio to extract a common stable derivative. -/
theorem terminal_eq (hS : R.Tracks s S)
    (hf : Passage.Regular S.f R.I n m H η) (hg : Passage.Regular S.g R.J n m H η)
    (ht : ∀ i < n, TimeEstimate η K (S.a i) (S.realized i)) (ho : OrdConnected R.I)
    (ha : a ∈ R.I) (hb : b ∈ R.I) (hz : z ∈ R.J) (hy : y ∈ R.J) :
    vertical U b z - vertical U a z - rho S.g n y z * (vertical U b y - vertical U a y) =
      (∫ u in a..b, ∑ i ∈ Finset.range n, (term S i u z - rho S.g n y z*term S i u y)) +
        deriv (coord S.g n) z * (difference S n a b z - difference S n a b y) := by
  rw [subtract_eq hS hf hg ht ho ha hb hz hy]
  congr 1
  rw [rho,← mul_assoc,div_mul_cancel₀ _ (hg.derivative le_rfl hy).2.1,mul_sub]

end Flows.Anosov.Relative
