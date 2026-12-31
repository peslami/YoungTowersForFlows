module

public import Flows.Framework.Cancellation.WidthMean

/-! # Width estimate for the positive dyadic indices -/

@[expose] public section
open MeasureTheory Set Filter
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

variable {m : Measure (X × (ℕ → ι))} [IsFiniteMeasure m] {η b t : ℝ} {j : ℕ}

/-- Removing the normalization.
The width bounds the product norm of an ordinary difference
by the width times the increment raised to the given exponent. -/
theorem entry_increment (h : Boxes.Geometry ν μ Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (he : 0 ≤ η) (he' : η ≤ 1) (n i : ℕ) (ht : 0 < t) (htb : t ≤ b) (hb : b ≤ 1) :
    let F := V.entryIterate B v n i
    let A := V.entryWidth m B v n i η
    Integrable (fun z => (F z.1 z.2 - F z.1 (z.2+t)) ^ 2) (m.prod volume) ∧
    (∫ z, (F z.1 z.2 - F z.1 (z.2+t)) ^ 2 ∂m.prod volume) ≤ (b ^ η * A)^2 := by
  intro F A
  obtain ⟨hi,hw⟩ := (V.entryWidth_bounds (m := m) h hv hc ha he he' n i).2 t
    ⟨ht,htb.trans hb⟩
  obtain ⟨hA,hk⟩ := Real.sqrt_le_iff.mp hw
  let G := uncurry (V.entryDifference B v n i η t)
  have hd : (fun z : (X × (ℕ → ι)) × ℝ => (F z.1 z.2 - F z.1 (z.2+t)) ^ 2) =
      fun z => (t ^ η)^2 * G z ^ 2 := by
    funext z
    rw [← mul_pow]
    unfold G uncurry entryDifference F
    rw [← mul_assoc, Real.rpow_neg ht.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos ht η).ne',
      one_mul]
  rw [hd,integral_const_mul]
  refine ⟨hi.const_mul _,?_⟩
  rw [mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow ht.le htb he) 2)
    hk (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)

/-- Control by the width.
At every positive dyadic index, combine the endpoint bound
with the increment estimate for the same iterate. The mass
factor is explicit so the result applies to all finite weights. -/
theorem entryIterate_width (h : Boxes.Geometry ν μ Z weights D α r B)
    (hu : u.Amplitude γ 1) (hj : 0 < j)
    (hv : EntryEstimates T (T.entry u w Q j) γ C (dyadicWidth Q j))
    (hc : 0 ≤ C) (he : 0 ≤ η) (he' : η ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) (n i : ℕ) :
    productHeight m (V.entryIterate B (T.entry u w Q j) n i) ≤
      2*(Real.sqrt (m.real univ) * (2 * dyadicWidth Q j) / b +
        b ^ η * V.entryWidth m B (T.entry u w Q j) n i η) := by
  have ha : 0 < dyadicWidth Q j := by unfold dyadicWidth; positivity
  have hm := (V.entryIterate_average h hv n i).1.1
  have hi := (HeightBound.product (m := m) hm
    (fun z => (V.entryIterate_bounds h hv n i z).1) hc).1
  have hw := (V.entryWidth_bounds (m := m) h hv hc ha he he' n i).2 1 ⟨one_pos,le_rfl⟩
  have hk := (Real.sqrt_le_iff.mp hw.2).1
  let F := V.entryIterate B (T.entry u w Q j) n i
  have hm' : Measurable (uncurry (fun p => heightBlock b (F p))) := by
    have ht : Measurable (fun z : ((X × (ℕ → ι)) × ℝ) × ℝ =>
        F z.1.1 (z.1.2+z.2)) := hm.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).add measurable_snd))
    exact ht.stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨hx,hy⟩ := HeightBound.product (m := m) hm'
    (V.entryIterate_block h hu hj hb hv n i) (by positivity)
  exact product_block_bound hm hi hb (mul_nonneg (by positivity) hk) hx hy
    (fun t ht => V.entry_increment h hv hc ha he he' n i ht.1 ht.2 hb')

end
end Flows.Framework.YoungStructure.Realization
