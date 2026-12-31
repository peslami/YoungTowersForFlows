module

public import Flows.Anosov.Records.RecordsCost

/-! # Weighted sums over stopping intervals -/

@[expose] public section
open Set MeasureTheory Real Filter
open scoped ENNReal Function
noncomputable section
namespace Flows.Anosov.Records
variable {X I J : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {Q E : J → Set X} {P : Set X} {r : J → ℝ} {B C : ℝ}
    {f : X → ℝ} [Countable J]

/-- Preceding records.
Integrate over the disjoint sets with the same preceding record. -/
theorem preceding_integral (hp : MeasurableSet P) (hm : ∀ j, MeasurableSet (Q j))
    (hs : ∀ j, Q j ⊆ P) (hr : ∀ j, 0 ≤ r j) (hc : 0 ≤ C)
    (hb : ∀ S : Finset J, ∀ x ∈ P, (∀ j ∈ S, x ∈ Q j) → ∑ j ∈ S, r j ≤ B)
    (he : ∀ j, MeasurableSet (E j)) (hd : Pairwise (AEDisjoint ν on E))
    (hf : ∀ x, 0 ≤ f x) (hi : ∀ j, IntegrableOn f (E j) ν)
    (hu : ∀ j, (∫ x in E j, f x ∂ν) ≤ C * (ν.real (Q j)*r j)) :
    IntegrableOn f (⋃ j, E j) ν ∧
    (∫ x in ⋃ j, E j, f x ∂ν) ≤ C * (ν.real P * B) := by
  obtain ⟨ht,ht'⟩ := record_cost (ν := ν) hp hm hs hr hb
  have hh := ht.mul_left C
  have ha := hh.of_nonneg_of_le (fun _ => integral_nonneg hf) hu
  have hn (x) : ‖f x‖ = f x := Real.norm_of_nonneg (hf x)
  have h := integrableOn_iUnion_of_summable_integral_norm hi (by simpa only [hn] using ha)
  refine ⟨h,?_⟩
  rw [integral_iUnion_ae (fun i => (he i).nullMeasurableSet) hd h]
  refine (ha.tsum_le_tsum hu hh).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left ht' hc

/-- Weighted stopping bound.
Apply the two partitions of the chosen subset and the lower mass bound. -/
theorem Stopping.weighted_bound [Countable I] (D : Stopping ν I)
    {a : I → ℝ} (hp : MeasurableSet P) (hm : ∀ j, MeasurableSet (Q j))
    (hs : ∀ j, Q j ⊆ P) (hr : ∀ j, 0 ≤ r j) (hc : 0 ≤ C) (hB : 0 ≤ B)
    (hb : ∀ S : Finset J, ∀ x ∈ P, (∀ j ∈ S, x ∈ Q j) → ∑ j ∈ S, r j ≤ B)
    (he : ∀ j, MeasurableSet (E j)) (hd : Pairwise (AEDisjoint ν on E))
    (hf : ∀ x, 0 ≤ f x) (hi : ∀ j, IntegrableOn f (E j) ν)
    (hu : ∀ j, (∫ x in E j, f x ∂ν) ≤ C * (ν.real (Q j)*r j))
    (hy : (⋃ j, E j) =ᵐ[ν] D.Y) (hmass : ν.real P ≤ 2*ν.real D.Y)
    (hs' : ∀ i, ∀ᵐ x ∂ν.restrict (D.piece i ∩ D.Y), f x = a i) :
    Summable (fun i => (D.weight i).toReal * a i) ∧
      (∑' i, (D.weight i).toReal * a i) ≤ 2*C*B := by
  obtain ⟨h₁,h₂⟩ := preceding_integral hp hm hs hr hc hb he hd hf hi hu
  have hw := D.partition_sum ((integrableOn_congr_set_ae hy).mp h₁) hs'
  refine ⟨hw.summable,hw.tsum_eq.trans_le ?_⟩
  have hy' : 0 < ν.real D.Y := ENNReal.toReal_pos D.pos.ne' (measure_ne_top _ _)
  rw [div_le_iff₀ hy',← setIntegral_congr_set hy]
  refine h₂.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmass hB)
    hc).trans_eq ?_)
  ring

end Flows.Anosov.Records
