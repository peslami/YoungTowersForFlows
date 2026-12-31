module

public import Flows.Anosov.RelativeMotion.RelativeTransport

/-! # Differentiation in the unstable label -/

@[expose] public section
open Set Filter Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {n i : ℕ} {S : Itinerary A n} {x z r m H K η : ℝ}
    {s : Finset (Box A)} {U : Box A} {R : Slice U n r}

/-- Derivative of the stable time term.
Use the mixed derivative and both signed coordinate derivatives. -/
theorem partial_deriv (hS : R.Tracks s S)
    (hf : Passage.Regular S.f R.I n m H η) (hi : i < n)
    (ht : TimeEstimate η K (S.a i) (S.realized i)) (hx : x ∈ R.I) (hz : z ∈ R.J) :
    HasDerivAt (fun u => partialTime S i u z) (term S i x z) x := by
  have hd := (ht _ (hS.realized hi.le hx hz)).1.self_of_nhds.1
  have hh := (hd.comp x (hf.derivative hi.le hx).1.hasDerivAt).const_mul
    (deriv (coord S.g i) z)
  unfold term mixed
  rw [show deriv (coord S.f i) x * deriv (coord S.g i) z *
      rate (S.a i) (coord S.f i x,coord S.g i z) =
      deriv (coord S.g i) z * (rate (S.a i) (coord S.f i x,coord S.g i z) *
      deriv (coord S.f i) x) by ring]
  exact hh

/-- Continuity of the mixed terms.
Vary the unstable coordinate with the stable label fixed. -/
theorem term_continuous (hS : R.Tracks s S)
    (hf : Passage.Regular S.f R.I n m H η) (hi : i < n)
    (ht : TimeEstimate η K (S.a i) (S.realized i)) (hz : z ∈ R.J) :
    ContinuousOn (fun u => term S i u z) R.I := by
  apply ((continuous_derivative hf hi.le).mul continuousOn_const).mul
  intro x hx
  have hc := (hf.derivative hi.le hx).1.continuousAt
  have hd : Tendsto (fun u => K * dist (coord S.f i u) (coord S.f i x) ^ η)
      (𝓝[R.I] x) (𝓝 0) := by
    have hh := tendsto_const_nhds (x := K) |>.mul
      ((Real.continuous_rpow_const hf.exponent.le).continuousAt.tendsto.comp
        (hc.tendsto.dist (tendsto_const_nhds (x := coord S.f i x))))
    simpa [Real.zero_rpow hf.exponent.ne',Function.comp_def] using hh.mono_left
      (nhdsWithin_le_nhds (s := R.I))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hd
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hh := (ht _ (hS.realized hi.le hu hz)).2.2 _ (hS.realized hi.le hx hz)
  rw [← dist_eq_norm,Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at hh
  rw [Real.dist_eq]
  exact hh

/-- Integral of the sum.
Integrate the finite sum between the two unstable labels. -/
theorem sum_integral (hS : R.Tracks s S)
    (hf : Passage.Regular S.f R.I n m H η)
    (ht : ∀ i < n, TimeEstimate η K (S.a i) (S.realized i)) (ho : OrdConnected R.I)
    {a b : ℝ} (ha : a ∈ R.I) (hb : b ∈ R.I) (hz : z ∈ R.J) :
    (∫ u in a..b, ∑ i ∈ Finset.range n, term S i u z) =
      (∑ i ∈ Finset.range n, partialTime S i b z) - (∑ i ∈ Finset.range n, partialTime S i a z) := by
  have hs := ho.uIcc_subset ha hb
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => ∑ i ∈ Finset.range n, partialTime S i u z) ?_ ?_
  · intro x hx
    refine HasDerivAt.fun_sum (A := fun i u => partialTime S i u z) ?_
    intro i hi
    exact partial_deriv hS hf (Finset.mem_range.mp hi) (ht i (Finset.mem_range.mp hi)) (hs hx) hz
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_finsetSum
  intro i hi
  exact (term_continuous hS hf (Finset.mem_range.mp hi) (ht i (Finset.mem_range.mp hi)) hz).mono hs

end Flows.Anosov.Relative
