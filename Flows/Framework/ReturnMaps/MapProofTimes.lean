module

public import Flows.Framework.ReturnMaps.MapProof

/-! # Plaque estimates after grouping signed return times -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
open Tower
variable {X Y M : Type*} [MetricSpace X] [MetricSpace M] [MeasurableSpace M]
    {ψ : BorelFlow M} {b u : X × Y → M} {γ ζ ρ C : ℝ}

/-- Time estimates from completed passages.
The stable bound is tested at each number of original returns
whose total time does not exceed t. The original times can have
either sign. The grouped count uses only positive block times. -/
theorem TimeEstimates.of_passages {F : X → X} {r : X → ℝ}
    (hx : ∀ x z : X, dist x z ≤ 1) (hz : 0 < ζ) (hg : ζ ≤ γ) (hc : 0 ≤ C)
    (hs : ∀ g, UnitLip g → ∀ x y v t, 0 ≤ t → ∀ m, elapsed F r m x ≤ t →
      orbitDifference ψ g (b (x,y)) (b (x,v)) t t ≤ C * ρ ^ m)
    (hu : ∀ g, UnitLip g → ∀ x z y t, 1 ≤ t →
      orbitDifference ψ g (u (x,y)) (u (z,y)) (-t) (-t) ≤ C * dist x z ^ γ)
    (ht : ∀ g, UnitLip g → ∀ x y s a, |a| ≤ (1 : ℝ) →
      orbitDifference ψ g (ψ.act s (u (x,y))) (ψ.act s (u (x,y))) a 0 ≤ C * |a| ^ γ)
    {k : ℕ} {D : PartialReturn X} (hf : D.F = F^[k]) (hr : D.r = elapsed F r k) :
    TimeEstimates ψ b u D (ρ ^ k) ζ C where
  stable g h x y v t h₀ := by
    have h₁ := (D.greatest x h₀).1.2
    rw [hf,hr,elapsed_blocks] at h₁
    rw [← pow_mul]
    exact hs g h x y v t h₀ _ h₁
  unstable g h x z y t h₀ := (hu g h x z y t h₀).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge_of_imp dist_nonneg (hx x z) hg
      (fun _ he => by linarith)) hc)
  shift g h x y s a ha := (ht g h x y s a ha).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg _) ha hg
      (fun _ he => by linarith)) hc)

end Flows.Framework
