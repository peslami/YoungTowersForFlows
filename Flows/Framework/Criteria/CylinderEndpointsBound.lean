module

public import Flows.Framework.Criteria.CylinderEndpoints

/-! # The integrated cost of an endpoint restriction -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Cylinders
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {width : List ι → ℝ} {r η C c K lam E κ : ℝ} {m : Measure Y}

/-- An endpoint with a diameter threshold.
The stopping mass contributes the power of r divided by the
diameter. The endpoint estimate restricts each cylinder to A. -/
theorem exit_estimate (τ : List ι → Measure (Triple X))
    (hs : Sizes width lam) (hr : 0 < r) (hk : 0 < κ) (he : 0 ≤ E) (hK : 0 ≤ K)
    (hex : ∀ w, T.ν (exitSet T width r w) ≤ ENNReal.ofReal E *
      ENNReal.ofReal ((r / width w)^κ) * T.ν (wordStrip T.F T.A w))
    {t : ℝ} (ht : 0 < t) (A : Set X) (B : Set (Triple X))
    (hp : ∀ w, r ≤ width w → τ w B ≠ 0 → t*r ≤ width w ∧
      T.ν (wordStrip T.F T.A w) * τ w B ≤
        ENNReal.ofReal K * T.ν (A ∩ wordStrip T.F T.A w)) :
    (∫⁻ z, exitMeasures T width r τ z B ∂T.ν) ≤
      ENNReal.ofReal (E*K*(1-lam^κ)⁻¹ * t^(-κ)) * T.ν A := by
  let a (w : List ι) := if t*r ≤ width w then ENNReal.ofReal ((r / width w)^κ) else 0
  have ha (w) (hw : a w ≠ 0) :
      t*r ≤ width w ∧ a w ≤ ENNReal.ofReal ((r / width w)^κ) := by
    by_cases h : t*r ≤ width w
    · exact ⟨h,by simp [a,h]⟩
    exact (hw (ite_eq_right h)).elim
  rw [exit_integral]
  refine le_trans (b := ENNReal.ofReal (E*K) *
    ∑' w, a w * T.ν (A ∩ wordStrip T.F T.A w)) ?_ ?_
  · rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro w
    by_cases hw : r ≤ width w
    · by_cases hz : τ w B = 0
      · simp [hz]
      obtain ⟨htw,hb⟩ := hp w hw hz
      refine (mul_le_mul_left (hex w) (τ w B)).trans ?_
      rw [mul_assoc _ (T.ν _)]
      refine (mul_le_mul_right hb _).trans_eq ?_
      simp only [a,htw,ite_true,ENNReal.ofReal_mul he]
      ac_rfl
    have he₀ : exitSet T width r w = ∅ := eq_empty_of_forall_notMem fun _ h => hw h.2.1
    simp [he₀]
  refine (mul_le_mul_right (charge_sum T hs hr ht hk a ha A) _).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg he hK),mul_assoc (E*K)]

/-- Threshold for the first endpoint. A set on
which the third coordinate is at least t has zero mass when
the diameter is less than t times the scale. -/
theorem WordPair.threshold {w : List ι} {τ : Measure (Triple X)}
    (h : WordPair T m width r η C c K w τ) (hr : 0 < r)
    {A : Set X} {t : ℝ} (hp : τ {p | p.1 ∈ A ∧ t ≤ (p.2.2 : ℝ)} ≠ 0) :
    t*r ≤ width w := by
  by_contra hn
  apply hp
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [h.factor] with p he
  exact fun h => hn ((le_div_iff₀ hr).mp (h.2.trans_eq he))

end
end Flows.Framework.Cylinders
