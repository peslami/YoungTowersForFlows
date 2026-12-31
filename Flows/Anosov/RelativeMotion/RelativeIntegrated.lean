module

public import Flows.Anosov.RelativeMotion.RelativeOnePoint

/-! # Integrating mixed terms over an unstable interval -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {n : ℕ} {P : Parameters A} {R : Slice U n P.r}
    {S : Itinerary A n} {x y a b z G : ℝ} {J : Set ℝ} {w : ℝ → ℝ} {j : ℕ → ℝ}

/-- Integral of a finite block.
Allow either orientation of the unstable interval. -/
theorem block_bound {F : ℕ → ℝ → ℝ} {K : ℝ} {I : Finset ℕ} {p : ℕ → ℝ}
    (h : ∀ i ∈ I, ∀ u ∈ uIcc a b, |F i u| ≤ K * p i) :
    |∫ u in a..b, ∑ i ∈ I, F i u| ≤ K * (∑ i ∈ I, p i) * |b-a| := by
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  rw [Real.norm_eq_abs,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (fun i hi => h i hi u (uIoc_subset_uIcc hu)))

/-- Direct and subtracted blocks.
Retain the initial width as a factor of the integral bound. -/
theorem AtReference.integrated (h : AtReference P R S x y J w j G)
    (hab : uIcc a b ⊆ R.I) (hz : z ∈ J) {I : Finset ℕ} (hi : ∀ i ∈ I, i < n) :
    |∫ u in a..b, ∑ i ∈ I, term S i u z| ≤ P.termBound G * (∑ i ∈ I, j i) * |b-a| ∧
    |∫ u in a..b, ∑ i ∈ I, (term S i u z - rho S.g n y z*term S i u y)| ≤
      P.termBound G * (∑ i ∈ I, P.q^i*j i) * |b-a| ∧
    |∫ u in a..b, ∑ i ∈ I, (term S i u z - w z*term S i u y)| ≤
      P.termBound G * (∑ i ∈ I, P.q^i*j i) * |b-a| := by
  refine ⟨block_bound (F := fun i u => term S i u z) ?_,
    block_bound (F := fun i u => term S i u z - rho S.g n y z*term S i u y) ?_,
    block_bound (F := fun i u => term S i u z - w z*term S i u y) ?_⟩
  · exact fun i hI u hu => (h.one_flight (hi _ hI) (hab hu) hz).1
  · intro i hI u hu
    rw [← mul_assoc]
    exact (h.one_flight (hi _ hI) (hab hu) hz).2.1
  intro i hI u hu
  rw [← mul_assoc]
  exact (h.one_flight (hi _ hI) (hab hu) hz).2.2

end Flows.Anosov.Relative
