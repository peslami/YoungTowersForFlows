module

public import Flows.Anosov.RelativeMotion.RelativeIntervalConstants

/-! # Uniform interval norm bounds -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {n : ℕ} {P : Parameters A} {R : Slice U n P.r}
    {S : Itinerary A n} {x y a b c d v t G l : ℝ} {J : Set ℝ} {w : ℝ → ℝ} {j : ℕ → ℝ}

/-- Larger power bound.
Keep the same exponent and increase only the constant. -/
theorem PowerBound.mono {f : ℝ → ℝ → ℝ} {η E D : ℝ}
    (h : PowerBound J η E f) (he : E ≤ D) : PowerBound J η D f :=
  fun y hy z hz => (h y hy z hz).trans (mul_le_mul_of_nonneg_right he (by positivity))

/-- Weight at a fixed point.
Use the terminal derivative ratio on the full stable interval. -/
theorem AtReference.weight (h : AtReference P R S x y J w j G) (ho : OrdConnected J) :
    Weight J P.D (rho S.g n y) :=
  ⟨ho,(continuous_ratio (P.regular h.tracked).2 le_rfl y).mono h.inside,
    fun _ hz => (h.ratios n le_rfl _ hz).1⟩

/-- Three circuit estimates.
Include the unprojected circuit and both projections. -/
theorem AtReference.circuits (h : AtReference P R S x y (Icc v t) w j G)
    (hw : Reached (P := P) R S c d l) (ho : OrdConnected R.I)
    (ha : a ∈ R.I) (hb : b ∈ R.I) (hv : v < t) (hl : Weight (Icc v t) P.D w) :
    let f := (A.coefficients U.b).time a b
    let k := P.common G l * ((d-c) * dist (coord S.f n b) (coord S.f n a)^P.α)
    let Z := k * (1+∑ i ∈ Finset.range (n+1), P.q^i * j i)
    PowerBound (Icc v t) P.α (k * (1+∑ i ∈ Finset.range (n+1), j i)) f ∧
    PowerBound (Icc v t) P.α Z (project (rho S.g n y) v t f) ∧
    PowerBound (Icc v t) P.α Z (project w v t f) := by
  have h₁ := (full_start (P := P) h.tracked ha R.hy).1
  have h₂ := (full_start (P := P) h.tracked hb R.hy).1
  have hj : Icc v t ⊆ labels U :=
    fun _ hz => (full_start (P := P) h.tracked ha (h.inside hz)).2
  have hp := P.horizontal_bound h.tracked (ho.uIcc_subset ha hb) h.inside
  have hq (z) (hz : z ∈ Icc v t) := h.vertical_bound hw ho ha hb hz
  have ht := h.initial_width hw (ho.uIcc_subset ha hb)
  rw [mul_assoc (4 * _) (d-c)] at ht
  have hW := sub_pos.mpr hw.order
  have hc := P.sumBound_pos G hw.positive
  have hr := (P.smaller.trans P.unit).le
  have hn := Finset.sum_nonneg (s := Finset.range (n+1)) (fun i _ => (h.positive i).le)
  have hm := Finset.sum_nonneg (s := Finset.range (n+1)) (fun i _ =>
    mul_nonneg (pow_nonneg P.positive.le i) (h.positive i).le)
  have hd := (P.combine G hw.positive hn (by positivity) ht).1
  have he := (P.combine G hw.positive hm (by positivity) ht).2
  refine ⟨?_,?_,?_⟩
  · exact (circuit_bound h₁ h₂ hj P.interval hr (by positivity) hp
      (fun z hz => (hq z hz).1)).mono hd
  · exact (projected_bound h₁ h₂ hj hv (h.weight ordConnected_Icc) P.interval hr
      P.constant.le (by positivity) hp (v := y) (fun z hz => (hq z hz).2.1)).mono he
  exact (projected_bound h₁ h₂ hj hv hl P.interval hr P.constant.le
    (by positivity) hp (v := y) (fun z hz => (hq z hz).2.2)).mono he

end Flows.Anosov.Relative
