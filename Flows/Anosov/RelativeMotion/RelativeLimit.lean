module

public import Flows.Anosov.RelativeMotion.RelativeContinuous
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Uniform convergence for a sequence of coordinate changes -/

@[expose] public section
open Set Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Passage
variable {g : ℕ → ℝ → ℝ} {J : Set ℝ} {i n : ℕ} {y z m H η ν R : ℝ}

/-- Geometric convergence.
Sum the increments and preserve the closed range bounds. -/
theorem geometric_limit {r : ℕ → ℝ → ℝ} {K q a b : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1)
    (hc : ∀ i, ContinuousOn (r i) J)
    (hb : ∀ i, ∀ z ∈ J, r i z ∈ Icc a b)
    (hd : ∀ i, ∀ z ∈ J, dist (r i z) (r (i+1) z) ≤ K*q^i) :
    ∃ l : ℝ → ℝ, ContinuousOn l J ∧ TendstoUniformlyOn r l atTop J ∧
    (∀ z ∈ J, l z ∈ Icc a b) ∧
    ∀ i, ∀ z ∈ J, dist (r i z) (l z) ≤ K*q^i/(1-q) := by
  have hp (z : ℝ) (hz : z ∈ J) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun i => r i z)
      q K hq' (fun i => hd i z hz))
  choose! l hl using hp
  have he (i) (z) (hz : z ∈ J) :=
    dist_le_of_le_geometric_of_tendsto (f := fun i => r i z)
      q K hq' (fun j => hd j z hz) (hl z hz) i
  have ht : Tendsto (fun i : ℕ => K*q^i/(1-q)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul K).div_const (1-q)
  have hu : TendstoUniformlyOn r l atTop J := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [ht.eventually_lt_const hε] with i hi
    intro z hz
    rw [dist_comm]
    exact (he i z hz).trans_lt hi
  exact ⟨l,hu.continuousOn (Eventually.of_forall hc).frequently,hu,
    fun z hz => isClosed_Icc.mem_of_tendsto (hl z hz)
      (Eventually.of_forall fun i => hb i z hz),he⟩

/-- Uniform convergence of relative derivatives.
Obtain a continuous limit and an explicit error at each finite depth. -/
theorem relative_limit (ho : OrdConnected J) (hy : y ∈ J)
    (hν : 0 < ν) (hR : 0 ≤ R) (h : ∀ n, Regular g J n m H η)
    (hlen : ∀ i, ∀ z ∈ J, dist (coord g i z) (coord g i y) ≤ R * exp (-ν*i)) :
    let D := distortionBound m H η ν R
    let q := exp (-ν*η)
    ∃ l : ℝ → ℝ, ContinuousOn l J ∧
      TendstoUniformlyOn (fun i => rho g i y) l atTop J ∧
      (∀ z ∈ J, l z ∈ Icc (exp (-D)) (exp D)) ∧
      ∀ i, ∀ z ∈ J, dist (rho g i y z) (l z) ≤
        incrementBound m H η ν R * q^i / (1-q) := by
  have hq : exp (-ν*η) < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hν) (h 0).exponent)
  exact geometric_limit (exp_pos _).le hq
    (fun i => continuous_ratio (h i) le_rfl y)
    (fun i z hz => bounds (h i) ho hν hR le_rfl hy hz (fun j _ => hlen j z hz))
    (fun i z hz => increment (h (i+1)) ho hν hR (Nat.lt_succ_self i) hy hz
      (fun j _ => hlen j z hz))

end Flows.Anosov.Relative
