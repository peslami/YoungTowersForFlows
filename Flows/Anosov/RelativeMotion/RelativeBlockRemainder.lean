module

public import Flows.Anosov.RelativeMotion.RelativeSeries

/-! # Difference after subtraction of the reference value -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {P : Parameters A} {n m : ℕ} {R : Slice U n P.r}
    {S : Itinerary A n} {x y z a b c d l G : ℝ} {J : Set ℝ} {w : ℝ → ℝ} {j : ℕ → ℝ}

/-- Adjusted vertical change.
Subtract the relative multiple of the stable coefficient difference. -/
def removed (U : Box A) (w : ℝ → ℝ) (y a b z : ℝ) :=
  vertical U b z - vertical U a z - w z * (vertical U b y - vertical U a y)

/-- Splitting at fixed depth.
Preserve the signed orientation of the initial unstable interval. -/
theorem AtReference.split (h : AtReference P R S x y J w j G)
    (hm : m ≤ n) (ho : OrdConnected R.I) (ha : a ∈ R.I) (hb : b ∈ R.I) (hz : z ∈ J) :
    let F := fun i u => term S i u z - w z * term S i u y
    removed U w y a b z - (∫ u in a..b, ∑ i ∈ Finset.range m, F i u) =
      (∫ u in a..b, ∑ i ∈ Finset.Ico m n, F i u) +
        (remainder S a b z - w z * remainder S a b y) := by
  intro F
  obtain ⟨hf,hg⟩ := P.regular h.tracked
  have ht := P.times n S h.tracked.2.1
  have hi (I : Finset ℕ) (hj : ∀ i ∈ I, i < n) :
      IntervalIntegrable (fun u => ∑ i ∈ I, F i u) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_finsetSum
    intro i hi
    have hu := hj i hi
    have hc {v} (hv : v ∈ J) := term_continuous h.tracked hf hu (ht i hu) (h.inside hv)
    exact ((hc hz).sub (continuousOn_const.mul (hc h.stable))).mono (ho.uIcc_subset ha hb)
  have he : (∫ u in a..b, ∑ i ∈ Finset.range n, F i u) =
      (∫ u in a..b, ∑ i ∈ Finset.range m, F i u) +
      (∫ u in a..b, ∑ i ∈ Finset.Ico m n, F i u) := by
    rw [← intervalIntegral.integral_add
      (hi _ (fun i h' => (Finset.mem_range.mp h').trans_le hm))
      (hi _ (fun i h' => (Finset.mem_Ico.mp h').2))]
    simp_rw [Finset.sum_range_add_sum_Ico _ hm]
  unfold F at he ⊢
  rw [removed,subtract_eq h.tracked hf hg ht ho ha hb (h.inside hz) (h.inside h.stable),he]
  unfold remainder
  ring

end Flows.Anosov.Relative
