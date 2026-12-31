module

public import Flows.Anosov.RelativeMotion.RelativeItineraries

/-! # Geometric control when the itinerary changes -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {U : Box A} {i n k : ℕ} {J : Set ℝ}
    {S : Itinerary A n} {T : Itinerary A k} {y z η ν m H K R : ℝ}
    {p : ℝ → M}

/-- Switch constant.
Combine distortion and the uniform coefficient bound. -/
def switchBound (m H η ν R K : ℝ) :=
  m⁻¹ * K * R ^ η * exp (distortionBound m H η ν R)

/-- Change of itinerary.
Estimate the difference of consecutive normalized derivatives for independent itineraries. -/
theorem switch_bound (hs : Follows U J p S) (ht : Follows U J p T)
    (hf : Passage.Regular S.g J n m H η) (hg : Passage.Regular T.g J k m H η)
    (hi : i ≤ n) (hj : i+1 ≤ k) (ho : OrdConnected J)
    (hc : Comparison η m K (S.W i) (T.W (i+1)))
    (hν : 0 < ν) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hw : ∀ j ≤ n, ∀ u ∈ J, ∀ v ∈ J, dist (coord S.g j u) (coord S.g j v) ≤ R*exp (-ν*j))
    (hy : y ∈ J) (hz : z ∈ J) :
    dist (rho S.g i y z) (rho T.g (i+1) y z) ≤ switchBound m H η ν R K * exp (-ν*η)^i := by
  let a := fun u => deriv (coord T.g (i+1)) u / deriv (coord S.g i) u
  obtain ⟨ha,hb⟩ := quotient hs ht hf hg hi hj ho hc
    (mul_nonneg hR (exp_pos _).le) (hw i hi)
  have hd : |a z-a y| ≤ K * (R*exp (-ν*i))^η := hb z hz y hy
  rw [Real.mul_rpow hR (exp_pos _).le,← Real.exp_mul,show -ν*(i:ℝ)*η = i*(-ν*η)
    by ring,exp_nat_mul] at hd
  have hm := hf.positive
  have hn : a y ≠ 0 := abs_pos.mp (hm.trans_le (ha y hy))
  have he : rho T.g (i+1) y z = a z / a y * rho S.g i y z := by
    have hy' := (hf.derivative hi hy).2.1
    have hz' := (hf.derivative hi hz).2.1
    have hu := (hg.derivative hj hy).2.1
    unfold a rho
    field_simp
  have hu := (bounds hf ho hν hR hi hy hz (fun j hj => hw j hj.le z hz y hy)).2
  rw [dist_comm,Real.dist_eq,he,← sub_one_mul,div_sub_one hn,abs_mul,abs_div,
    abs_of_pos (positive hf ho hi hy hz)]
  refine (mul_le_mul (div_le_div₀ (by positivity) hd hm (ha y hy)) hu
    (positive hf ho hi hy hz).le (by positivity)).trans_eq ?_
  unfold switchBound
  ring

end Flows.Anosov.Relative
