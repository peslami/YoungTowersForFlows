module

public import Flows.Anosov.RelativeMotion.RelativeLocalDensity

/-! # Uniqueness of the local density -/

@[expose] public section
open Set Metric Filter MeasureTheory MeasurableSpace
noncomputable section
namespace Flows.Anosov.Relative
variable {m : Measure (ℝ × ℝ)} {u v w z : ℝ} {f g : ℝ × ℝ → ℝ}

/-- Countable spanning family.
Exhaust the line by half-open intervals. -/
theorem half_open_spanning :
    IsCountablySpanning {S : Set ℝ | ∃ a b, a < b ∧ Ioc a b = S} := by
  refine ⟨fun n => Ioc (-(n:ℝ)-1) (n+1),fun n => ⟨_,_,?_,rfl⟩,?_⟩
  · linarith [(Nat.cast_nonneg (α := ℝ) n)]
  ext x
  simp only [mem_univ,iff_true,mem_iUnion,mem_Ioc]
  obtain ⟨n,hn⟩ := exists_nat_gt |x|
  exact ⟨n,by linarith [neg_le_abs x],by linarith [le_abs_self x]⟩

/-- Equality on a half-open rectangle.
Use uniqueness on the generating family of subrectangles. -/
theorem eq_on_cells (hu : u < v) (hw : w < z)
    (hf : IntegrableOn f (Ioc u v ×ˢ Ioc w z) m)
    (hg : IntegrableOn g (Ioc u v ×ˢ Ioc w z) m)
    (h : ∀ a b c d : ℝ, a < b → c < d → Ioc a b ×ˢ Ioc c d ⊆ Ioc u v ×ˢ Ioc w z →
      (∫ p in Ioc a b ×ˢ Ioc c d, f p ∂m) = ∫ p in Ioc a b ×ˢ Ioc c d, g p ∂m) :
    f =ᵐ[m.restrict (Ioc u v ×ˢ Ioc w z)] g := by
  let C := {S : Set ℝ | ∃ a b, a < b ∧ Ioc a b = S}
  have hc : generateFrom C = (inferInstance : MeasurableSpace ℝ) :=
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc ℝ)).symm
  have hp : IsPiSystem C := isPiSystem_Ioc id id
  have hs := half_open_spanning
  unfold IntegrableOn at hf hg
  apply hf.ae_eq_of_withDensityᵥ_eq hg
  refine VectorMeasure.ext_of_generateFrom _ ?_ (generateFrom_eq_prod hc hc hs hs).symm
    (hp.prod hp) ?_
  · intro S hS
    have hm : MeasurableSet S := by
      rcases hS with ⟨_,⟨a,b,_,rfl⟩,_,⟨c,d,_,rfl⟩,rfl⟩
      exact measurableSet_Ioc.prod measurableSet_Ioc
    rw [withDensityᵥ_apply hf hm,withDensityᵥ_apply hg hm,Measure.restrict_restrict hm]
    rcases eq_empty_or_nonempty (S ∩ Ioc u v ×ˢ Ioc w z) with he|he
    · simp [he]
    have hT : Ioc u v ×ˢ Ioc w z ∈ image2 (· ×ˢ ·) C C :=
      ⟨_,⟨u,v,hu,rfl⟩,_,⟨w,z,hw,rfl⟩,rfl⟩
    obtain ⟨_,⟨a,b,hab,rfl⟩,_,⟨c,d,hcd,rfl⟩,e⟩ := hp.prod hp _ hS _ hT he
    rw [← e]
    exact h a b c d hab hcd (e.subset.trans inter_subset_right)
  rw [withDensityᵥ_apply hf MeasurableSet.univ,withDensityᵥ_apply hg MeasurableSet.univ,
    Measure.restrict_univ]
  exact h u v w z hu hw Subset.rfl

variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M} {U : Passage.Box A}

/-- Equality on a closed rectangle.
Remove the null boundary. -/
theorem eq_on_closed_cells (B : Visits.MeasuredBox μ U)
    (hu : u < v) (hw : w < z) (hi : Icc u v ⊆ ball (0:ℝ) U.r)
    (hj : Icc w z ⊆ ball (0:ℝ) U.r)
    (hf : IntegrableOn f (Icc u v ×ˢ Icc w z) B.m)
    (hg : IntegrableOn g (Icc u v ×ˢ Icc w z) B.m)
    (h : ∀ a b c d : ℝ, a < b → c < d → Icc a b ⊆ Icc u v → Icc c d ⊆ Icc w z →
      (∫ p in Icc a b ×ˢ Icc c d, f p ∂B.m) = ∫ p in Icc a b ×ˢ Icc c d, g p ∂B.m) :
    f =ᵐ[B.m.restrict (Icc u v ×ˢ Icc w z)] g := by
  have i := hi.trans (inner_labels U)
  have j := hj.trans (inner_labels U)
  rw [Measure.restrict_congr_set (cell_ae B hu.le hw.le i j)]
  have he : Ioc u v ×ˢ Ioc w z ⊆ Icc u v ×ˢ Icc w z := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  refine eq_on_cells hu hw (hf.mono_set he) (hg.mono_set he) ?_
  intro a b c d hab hcd hs
  obtain ⟨ha,hc⟩ := cell_subset hab hcd hs
  rw [← Measure.restrict_congr_set (cell_ae B hab.le hcd.le (ha.trans i) (hc.trans j))]
  exact h a b c d hab hcd ha hc

end Flows.Anosov.Relative
