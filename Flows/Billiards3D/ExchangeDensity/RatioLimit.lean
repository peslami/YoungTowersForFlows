import Flows.Billiards3D.ExchangeDensity.DensityRatio
import Flows.Billiards3D.ExchangeDensity.FiniteCost
import Flows.Billiards3D.ExchangeDensity.FiniteDensity

/-! # The density bound for finite segments

Approximate both target segments on their fixed finite words. No regular
continuation of either target segment is required, and the depth stays fixed.
-/

open Set Billiard3D Real Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table}

/-- Each half is tested against its supplying orbit, with both tests at zero. -/
def BothInputs (w u : Orbit T) (p : States) (n : ℕ) (c D s α : ℝ) : Prop :=
  (∀ i ∈ Icc (-(n:ℤ)) 0, FiniteInput w (splice w u) p c D s α i) ∧
  (∀ i ∈ Icc 0 (n:ℤ), FiniteInput u (splice w u) p c D s α i)

/-- Finite exchange density without a choice of bilateral regular extensions.
The density constant is chosen before the depth. The thresholds for the two
approximating sequences may depend on the fixed segments and their depth. -/
theorem segment_ratio (hT : T.FiniteHorizon) (d : Control T) {c D s α : ℝ}
    (hc : 0 < c) (hD : 0 < D) (ha : 0 < α) (hs : 7*α/4 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (w u : Orbit T) (p q : States),
    Crossed (some n) w u p → Crossed (some n) u w q →
    BothInputs w u p n c D s α → BothInputs u w q n c D s α →
    endDensity w n * endDensity u n ≤
      C * (segmentDensity T (splice w u) p n * segmentDensity T (splice u w) q n) := by
  obtain ⟨B,hB,hcost⟩ := summable_cost (half_pos hc) (mul_pos two_pos hD) ha hs
  obtain ⟨C,hC,hratio⟩ := finite_density_ratio_of_words hT d hB.le
  refine ⟨C,hC,?_⟩
  intro n hn w u p q hp hq hp' hq'
  obtain ⟨a,ha'⟩ := hp.toSegment.approx hT hn
  obtain ⟨b,hb'⟩ := hq.toSegment.approx hT hn
  have ht := ((ha'.density hT hn hp.toSegment).mul (hb'.density hT hn hq.toSegment)).const_mul C
  apply ge_of_tendsto ht
  filter_upwards [ha'.eventually_input hc hD le_rfl (by omega : (0:ℤ) ≤ n) hp'.1,
    ha'.eventually_input hc hD (by omega : -(n:ℤ) ≤ 0) le_rfl hp'.2,
    hb'.eventually_input hc hD le_rfl (by omega : (0:ℤ) ≤ n) hq'.1,
    hb'.eventually_input hc hD (by omega : -(n:ℤ) ≤ 0) le_rfl hq'.2] with j hl hr hl' hr'
  exact hratio n hn w u (a j) (b j) (fun _ hi => (hl _ hi).1.symm)
    (fun _ hi => (hr _ hi).1.symm) (fun _ hi => (hl' _ hi).1.symm)
    (fun _ hi => (hr' _ hi).1.symm) ((hcost _ _ n).1 hl) ((hcost _ _ n).2 hr)
    ((hcost _ _ n).1 hl') ((hcost _ _ n).2 hr')

end Flows.Billiards3D.Section.Polygon
end
