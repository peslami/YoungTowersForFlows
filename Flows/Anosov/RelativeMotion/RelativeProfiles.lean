module

public import Flows.Anosov.RelativeMotion.RelativeEligible

/-! # Continuity of the family of relative derivatives -/

@[expose] public section
open Set Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {U : Box A} {I J : Set ℝ}
    {y η ν m H K R : ℝ} {p : ℝ → ℝ → M} {s : Finset (Box A)}

/-- Uniform continuity at each label.
Use a common tolerance for every stable argument. -/
def UniformOn (I J : Set ℝ) (l : ℝ → ℝ → ℝ) :=
  ∀ x ∈ I, ∀ ε > 0, ∀ᶠ w in 𝓝[I] x, ∀ z ∈ J, dist (l w z) (l x z) < ε

/-- Continuous dependence on the unstable label.
Reuse a common finite itinerary near the initial label. -/
theorem profiles (ho : OrdConnected J) (hy : y ∈ J)
    (hc : ∀ V ∈ s, ∀ W ∈ s, Comparison η m K V W)
    (hν : 0 < ν) (he : 0 < η) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (ha : ∀ x ∈ I, ∀ n : ℕ, ∃ S : Itinerary A n,
      ∀ᶠ w in 𝓝[I] x, Eligible s U J (p w) m H η ν R S) :
    let D := distortionBound m H η ν R
    let q := exp (-ν*η)
    ∃ l : ℝ → ℝ → ℝ, UniformOn I J l ∧ ∀ x ∈ I,
      ContinuousOn (l x) J ∧ (∀ z ∈ J, l x z ∈ Icc (exp (-D)) (exp D)) ∧
      ∀ n (S : Itinerary A n), Eligible s U J (p x) m H η ν R S →
      ∀ i ≤ n, ∀ z ∈ J, dist (rho S.g i y z) (l x z) ≤
        switchBound m H η ν R K * q^i / (1-q) := by
  have hm (x) (hx : x ∈ I) (n : ℕ) :
      ∃ S : Itinerary A n, Eligible s U J (p x) m H η ν R S := by
    obtain ⟨S,hS⟩ := ha x hx n
    exact ⟨S,hS.self_of_nhdsWithin hx⟩
  choose! l hl using fun x hx => common_limit ho hy hc hν hR hK (hm x hx)
  refine ⟨l,?_,hl⟩
  intro x hx ε hε
  let q := exp (-ν*η)
  let B := switchBound m H η ν R K
  have hq : q < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hν) he)
  have ht : Tendsto (fun i : ℕ => B*q^i/(1-q)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le hq).const_mul B).div_const (1-q)
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (half_pos hε)).exists
  obtain ⟨S,hS⟩ := ha x hx n
  have hs := hS.self_of_nhdsWithin hx
  filter_upwards [hS,self_mem_nhdsWithin] with w hw hw'
  intro z hz
  have hu := (hl x hx).2.2 n S hs n le_rfl z hz
  have hv := (hl w hw').2.2 n S hw n le_rfl z hz
  rw [dist_comm] at hv
  exact (dist_triangle _ (rho S.g n y z) _).trans_lt
    ((add_lt_add (hv.trans_lt hn) (hu.trans_lt hn)).trans_eq (add_halves ε))

end Flows.Anosov.Relative
