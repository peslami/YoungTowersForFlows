module

public import Flows.Anosov.Records.RecordsArrival

/-! # Control of all arrivals above a threshold -/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Flows.Anosov.Records
variable {X J : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {Q Z Y : J → Set X} {w : X → ℝ} {E : Set X} {t : J → ℕ} {s : J → ℝ}
    {A c C L d m θ : ℝ}

/-- Destination estimate.
Combine the cost at each record with the pointwise bound on overlapping scales. -/
theorem destination (hw : Integrable w ν) (hw2 : Integrable (fun x => w x ^ 2) ν)
    (hw' : ∀ᵐ x ∂ν, 0 < w x) (hA : 0 < A) (hc : 0 < c) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hd : 0 < d) (hm : 0 < m) (ht : 0 < θ) (hs : ∀ i, m*d ≤ s i)
    (hi : ∀ᵐ x ∂ν, Set.InjOn t {i | x ∈ Q i})
    (hu : ∀ᵐ x ∂ν, ∀ i, x ∈ Q i → ∀ j, x ∈ Q j → t i ≤ t j →
      s j ≤ A*exp (-(c*↑(t j-t i)))*s i)
    (hq : ∀ j, MeasurableSet (Q j)) (hz : ∀ j, Z j ⊆ Q j)
    (hy : ∀ j, 0 < ν.real (Y j)) (hp : ∀ j, ν.real (Q j) ≤ 2 * ν.real (Y j))
    (hj : ∀ j, ν.real (Z j) ≤ C * ((d/s j)^θ)^2 * ν.real (Q j))
    (hl : ∀ᵐ x ∂ν, ∀ j, x ∈ Q j → (∫ v in Q j, w v ^ 2 ∂ν) ≤ L * w x ^ 2 * ν.real (Q j)) :
    Summable (fun j => ((∫ v in Z j, w v ∂ν) / ν.real (Y j)) * ν.real (Q j ∩ E)) ∧
    ∑' j, ((∫ v in Z j, w v ∂ν) / ν.real (Y j)) * ν.real (Q j ∩ E) ≤
      ((L+C) * scaleBound A c θ * m^(-θ)) * ∫ x in E, w x ∂ν := by
  apply destination_sum hw hq
  · intro j
    exact div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae (hw'.mono fun _ h => h.le))) (hy j).le
  filter_upwards [hw',hi,hu,hl] with x hwx hix hux hlx
  intro S hx
  calc
    _ ≤ ∑ j ∈ S, (L+C) * (d/s j)^θ * w x := by
      refine Finset.sum_le_sum fun j hj' => ?_
      have hs' := (mul_pos hm hd).trans_le (hs j)
      exact origin_cost hw hw2 (hz j) (hy j) (hp j) hwx
        (rpow_pos_of_pos (div_pos hd hs') _) hC hL (hj j) (hlx j (hx j hj'))
    _ = (L+C) * (∑ j ∈ S, (d/s j)^θ) * w x := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (L+C) * (scaleBound A c θ * m^(-θ)) * w x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (overlap_at x hA hc hm hd ht hs hix hux S hx) (add_nonneg hL hC)) hwx.le
    _ = _ := by ring

end Flows.Anosov.Records
