module

public import Flows.Anosov.Pressure.PlaqueTail

/-! # Lower mass from separated sums -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

/-- Uniform lower mass.
Take a finite subcover of the closed initial interval, then choose a
separated sum at a time later than every duration in that subcover. -/
theorem PackingLower.mass (hl : PackingLower C φ P δ ρ c)
    (hu : PackingUpper C φ P r ρ B) (hc : Translated C)
    (ha : 0 < a) (hf : HolderControl φ α K) (hα : 0 < α) (hB : 0 < B)
    (hD : D ∈ C) (p : ℝ) :
    ENNReal.ofReal (c / (exp (K / (a*α) * r^α) * B)) ≤
      D.leafMeasure ha φ P r (closedBall p δ) := by
  classical
  rw [D.measure_eq ha measurableSet_closedBall]
  let U := D.family φ P r
  refine le_iSup_of_le (0 : ℝ) ?_
  refine le_iInf fun E => ?_
  have hsub : closedBall p δ ⊆ ⋃ i : E.val, U.ball i.val := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (E.property.2.2 hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx'⟩
  obtain ⟨S,hS⟩ := (isCompact_closedBall p δ).elim_finite_subcover
    (fun i : E.val => U.ball i.val) (fun i => hc.isOpen_ball hD i.val.1 i.val.2 r) hsub
  obtain ⟨T,hT⟩ := (S.finite_toSet.image (fun i => i.val.2)).bddAbove
  obtain ⟨t,ht,F,hF,hsep,hs⟩ := hl D hD p T
  let W := exp (K / (a*α) * r^α) * B
  have hW : 0 < W := by unfold W; positivity
  have he : c / W ≤ ∑ i ∈ S, exp (U.logCost i.val) := by
    rw [div_le_iff₀ hW,mul_comm,Finset.mul_sum]
    refine hs.trans ?_
    calc
      _ ≤ ∑ x ∈ F, ∑ i ∈ S, if x ∈ U.ball i.val then D.weight φ P t x else 0 := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hS (mem_closedBall.mpr
          (by rw [dist_comm]; exact hF x hx)))
        have hle := Finset.single_le_sum (s := S)
          (f := fun j => if x ∈ U.ball j.val then D.weight φ P t x else 0)
          (fun j _ => by split; exact (exp_pos _).le; exact le_rfl) hi
        rwa [ite_eq_left hi'] at hle
      _ ≤ _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro i hi
        rw [← Finset.sum_filter]
        refine hu.tail hc ha hf hα hD i.val.1 (E.property.2.1 i.val i.property)
          ((hT (mem_image_of_mem _ hi)).trans ht) ?_ ?_
        · exact fun x hx y hy => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
        · exact fun x hx => (Finset.mem_filter.mp hx).2
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => (exp_pos _).le)]
  exact sum_le_tsum S

end Flows.Anosov.Flow.LeafDistance
