module

public import Flows.Framework.Cancellation.EntryIterate

/-! # The supremum of the weighted translate differences -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} {F : Z → ℝ → ℝ}
    {C K t a η : ℝ}

/-- Product height norm.
Use the given base measure without renormalizing its mass. -/
def productHeight (m : Measure Z) (F : Z → ℝ → ℝ) :=
  Real.sqrt (∫ z, uncurry F z ^ 2 ∂m.prod volume)

/-- Passage to a finite base measure.
Integrate a uniform square bound over the base. -/
theorem HeightBound.product [IsFiniteMeasure m] (hm : Measurable (uncurry F))
    (hb : ∀ z, HeightBound (F z) K) (hk : 0 ≤ K) :
    Integrable (fun z => uncurry F z ^ 2) (m.prod volume) ∧
    productHeight m F ≤ Real.sqrt (m.real univ) * K := by
  let G := fun p : Z × ℝ => F p.1 p.2 ^ 2
  have hg : Measurable G := hm.pow_const _
  have hi : Integrable G (m.prod volume) := by
    refine (integrable_prod_iff hg.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun z => (hb z).2.1,(integrable_const (K^2)).mono'
        hg.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [G,Real.norm_of_nonneg (sq_nonneg _)] using (hb z).2.2
  refine ⟨hi,Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) hk,?_⟩⟩
  change (∫ p, G p ∂m.prod volume) ≤ _
  rw [integral_prod G hi,mul_pow,Real.sq_sqrt measureReal_nonneg]
  exact (integral_mono hi.integral_prod_left (integrable_const (K^2))
    (fun z => (hb z).2.2)).trans_eq (by rw [integral_const,smul_eq_mul])

/-- Uniform scale bound.
Use the linear estimate below the scale and the constant
estimate above it. -/
theorem translate_scale (hc : 0 ≤ C) (ha : 0 < a) (ht : 0 < t)
    (he : 0 ≤ η) (he' : η ≤ 1) :
    t ^ (-η) * min (2*C) (t*(C/a)) ≤ 2*C * a ^ (-η) := by
  rcases le_total a t with h|h
  · rw [mul_comm]
    exact mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_nonpos ha h (neg_nonpos.mpr he))
      (by positivity) (by positivity)
  calc
    _ ≤ t ^ (-η) * (t*(C/a)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = t ^ (1-η) * (C/a) := by rw [Real.rpow_sub ht, Real.rpow_one,Real.rpow_neg ht.le]; ring
    _ ≤ a ^ (1-η) * (C/a) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ht.le h (sub_nonneg.mpr he')) (by positivity)
    _ = C * a ^ (-η) := by
      rw [Real.rpow_sub ha, Real.rpow_one,Real.rpow_neg ha.le]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end
end Flows.Framework

namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
open ProbabilityTheory
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {α r : ℝ}

variable {m : Measure (X × (ℕ → ι))} {η t : ℝ}

/-- Supremum over increments.
Take the upper bound over positive increments at most one,
with the same finite base measure at every increment. -/
def entryWidth (m : Measure (X × (ℕ → ι))) (B : Boxes.Data X (ℕ → ι))
    (v : X → ℝ → ℝ) (n i : ℕ) (η : ℝ) :=
  ⨆ t : Ioc (0 : ℝ) 1, productHeight m (V.entryDifference B v n i η t)

/-- Uniform weighted width.
The estimate applies to the weighted base measure with its
actual mass and also to any other finite base measure. -/
theorem entryWidth_bounds [IsFiniteMeasure m] (h : Boxes.Geometry ν μ Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (he : 0 ≤ η) (he' : η ≤ 1) (n i : ℕ) :
    V.entryWidth m B v n i η ≤ Real.sqrt (m.real univ) * (2*C * a ^ (-η)) ∧
    ∀ t : ℝ, t ∈ Ioc (0 : ℝ) 1 →
      Integrable (fun z => uncurry (V.entryDifference B v n i η t) z ^ 2) (m.prod volume) ∧
      productHeight m (V.entryDifference B v n i η t) ≤ V.entryWidth m B v n i η := by
  let _ : Nonempty (Ioc (0 : ℝ) 1) := ⟨⟨1,one_pos,le_rfl⟩⟩
  let H := fun t : Ioc (0 : ℝ) 1 => productHeight m (V.entryDifference B v n i η t)
  have hs (t : Ioc (0 : ℝ) 1) :
      Integrable (fun z => uncurry (V.entryDifference B v n i η t) z ^ 2) (m.prod volume) ∧
      H t ≤ Real.sqrt (m.real univ) * (2*C * a ^ (-η)) := by
    have ht := t.property.1
    obtain ⟨hm,hb⟩ := V.entryDifference_bounds h hv n i η ht
    have hp := HeightBound.product (m := m) hm hb (by positivity)
    exact ⟨hp.1,hp.2.trans (mul_le_mul_of_nonneg_left (translate_scale hc ha ht he he')
      (Real.sqrt_nonneg _))⟩
  refine ⟨ciSup_le (fun t => (hs t).2),fun t ht => ⟨(hs ⟨t,ht⟩).1,?_⟩⟩
  exact le_ciSup (f := H) ⟨_,forall_mem_range.mpr fun t => (hs t).2⟩ ⟨t,ht⟩

end
end Flows.Framework.YoungStructure.Realization
