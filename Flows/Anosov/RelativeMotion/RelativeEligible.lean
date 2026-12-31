module

public import Flows.Anosov.RelativeMotion.RelativeSwitch

/-! # A common limiting relative derivative -/

@[expose] public section
open Set Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {U : Box A} {i n k : ℕ} {J : Set ℝ}
    {S : Itinerary A n} {T : Itinerary A k} {y z η ν m H K R : ℝ}
    {p : ℝ → M} {s : Finset (Box A)}

/-- Admissible itineraries.
Collect the properties at fixed initial labels used for comparing prefixes. -/
structure Eligible (s : Finset (Box A)) (U : Box A) (J : Set ℝ) (p : ℝ → M)
    (m H η ν R : ℝ) (S : Itinerary A n) : Prop extends Follows U J p S where
  boxes : ∀ i ≤ n, S.W i ∈ s
  regular : Passage.Regular S.g J n m H η
  widths : ∀ i ≤ n, ∀ u ∈ J, ∀ v ∈ J,
    dist (coord S.g i u) (coord S.g i v) ≤ R * exp (-ν*i)

/-- Prefix comparison.
Use the same estimate at all admissible depths. -/
theorem Eligible.compare (hs : Eligible s U J p m H η ν R S)
    (ht : Eligible s U J p m H η ν R T)
    (hi : i ≤ n) (hj : i+1 ≤ k) (ho : OrdConnected J)
    (hc : ∀ V ∈ s, ∀ W ∈ s, Comparison η m K V W)
    (hν : 0 < ν) (hR : 0 ≤ R) (hK : 0 ≤ K) (hy : y ∈ J) (hz : z ∈ J) :
    dist (rho S.g i y z) (rho T.g (i+1) y z) ≤ switchBound m H η ν R K * exp (-ν*η)^i :=
  switch_bound hs.toFollows ht.toFollows hs.regular ht.regular hi hj ho
    (hc _ (hs.boxes _ hi) _ (ht.boxes _ hj)) hν hR hK hs.widths hy hz

/-- Common limit.
Approximate one continuous limit by every admissible itinerary. -/
theorem common_limit (ho : OrdConnected J) (hy : y ∈ J)
    (hc : ∀ V ∈ s, ∀ W ∈ s, Comparison η m K V W)
    (hν : 0 < ν) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (ha : ∀ n : ℕ, ∃ S : Itinerary A n, Eligible s U J p m H η ν R S) :
    let D := distortionBound m H η ν R
    let q := exp (-ν*η)
    ∃ l : ℝ → ℝ, ContinuousOn l J ∧
      (∀ z ∈ J, l z ∈ Icc (exp (-D)) (exp D)) ∧
      ∀ n (S : Itinerary A n), Eligible s U J p m H η ν R S →
      ∀ i ≤ n, ∀ z ∈ J, dist (rho S.g i y z) (l z) ≤
        switchBound m H η ν R K * q^i / (1-q) := by
  choose T hT using ha
  let q := exp (-ν*η)
  let B := switchBound m H η ν R K
  have hq : q < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hν) (hT 0).regular.exponent)
  obtain ⟨l,hl,_,hb,hd⟩ := geometric_limit (r := fun n => rho (T n).g n y)
    (exp_pos _).le hq
    (fun n => continuous_ratio (hT n).regular le_rfl y)
    (fun n z hz => bounds (hT n).regular ho hν hR le_rfl hy hz
      (fun j hj => (hT n).widths j hj.le z hz y hy))
    (fun n z hz => (hT n).compare (hT (n+1)) le_rfl le_rfl ho hc hν hR hK hy hz)
  refine ⟨l,hl,hb,?_⟩
  intro n S hS i hi z hz
  refine (dist_triangle _ (rho (T (i+1)).g (i+1) y z) _).trans ?_
  refine (add_le_add (hS.compare (hT (i+1)) hi le_rfl ho hc hν hR hK hy hz)
    (hd (i+1) z hz)).trans_eq ?_
  change B*q^i + B*q^(i+1)/(1-q) = B*q^i/(1-q)
  have hp := sub_pos.mpr hq
  field_simp
  ring

end Flows.Anosov.Relative
