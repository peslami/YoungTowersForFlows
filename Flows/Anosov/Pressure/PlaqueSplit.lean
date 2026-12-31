module

public import Flows.Anosov.Pressure.PlaqueUpper

/-! # Splitting a separated sum at an intermediate time -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

/-- Upper bound at a specified duration. -/
def BoundsSum (C : Set (LeafDistance A ℝ a)) (φ : M → ℝ) (P r t B : ℝ) :=
  ∀ D ∈ C, ∀ p : ℝ, ∀ F : Finset ℝ, (∀ x ∈ F, dist p x ≤ r) →
    D.SeparatedAt t (r/2) F → ∑ x ∈ F, D.weight φ P t x ≤ B

/-- Product bound with one distortion factor.
Cover the arc at the intermediate time by a maximal separated set.
Each part of the final sum uses the same bound at the remaining duration. -/
theorem BoundsSum.add (hc : Translated C) (ha : 0 < a) (hf : HolderControl φ α K)
    (hα : 0 < α) (hr : 0 < r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h₁ : BoundsSum C φ P r s c) (h₂ : BoundsSum C φ P r t B) (hB : 0 ≤ B) :
    BoundsSum C φ P r (s+t) (exp (K / (a*α) * r^α) * B * c) := by
  classical
  intro D hD p F hF hsep
  obtain ⟨G,hG,hsep',hcov⟩ := hc.net hD (half_pos hr) p r s
  let W := exp (K / (a*α) * r^α) * B
  have h₂' : BoundsSum C φ P r (s+t-s) B := by rwa [add_sub_cancel_left]
  calc
    _ ≤ ∑ x ∈ F, ∑ y ∈ G, if D.d s y x < r then D.weight φ P (s+t) x else 0 := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨y,hy,hy'⟩ := hcov x (mem_closedBall.mpr (by rw [dist_comm]; exact hF x hx))
      have hle := Finset.single_le_sum (s := G)
        (f := fun z => if D.d s z x < r then D.weight φ P (s+t) x else 0)
        (fun z _ => by split; exact (exp_pos _).le; exact le_rfl) hy
      rwa [ite_eq_left (hy'.trans_lt (half_lt_self hr))] at hle
    _ ≤ ∑ y ∈ G, W * D.weight φ P s y := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro y _
      rw [← Finset.sum_filter]
      refine tail_at h₂' hc ha hf hα hD y hs (le_add_of_nonneg_right ht) ?_ ?_
      · exact fun x hx z hz => hsep x (Finset.mem_filter.mp hx).1 z (Finset.mem_filter.mp hz).1
      · exact fun x hx => (Finset.mem_filter.mp hx).2
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h₁ D hD p G hG hsep') (mul_nonneg (exp_pos _).le hB)


end Flows.Anosov.Flow.LeafDistance
