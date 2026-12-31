module

public import Flows.Anosov.Pressure.PlaqueExtend

/-! # Separation of extensions and control of the enlarged interval -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

/-- Separation between different extensions.
Different centers are more than r/2 apart at the cut. After spending r/8
at each end, expansion by at least two restores the original separation. -/
theorem apart (hc : Translated C) (hD : D ∈ C) (ha : 0 < a) (ht : 0 ≤ t)
    (he : exp (-a*t) ≤ 1/2) (m : ℕ) {x y v w : ℝ}
    (hxy : r/2 < D.d s x y) (hv : D.d s x v ≤ r/8) (hw : D.d s y w ≤ r/8) :
    r/2 < D.d (s+m+t) v w := by
  obtain ⟨_,_,e,_,_,hd⟩ := hc.coordinates hD s
  have h₀ : r/4 < D.d s v w := by
    rw [hd] at hxy hv hw ⊢
    rw [dist_comm (e y)] at hw
    linarith only [hxy,hv,hw,dist_triangle4 (e x) (e v) (e w) (e y)]
  have hb : exp (-a*(s+m+t-s)) ≤ 1/2 := by
    refine le_trans (exp_le_exp.mpr ?_) he
    exact mul_le_mul_of_nonpos_left (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith)
  have hh := D.contract s (s+m+t) (by linarith [Nat.cast_nonneg (α := ℝ) m]) v w
  have hl := hh.trans (mul_le_mul_of_nonneg_right hb (dist_nonneg.trans (D.ambient _ _ _)))
  linarith only [h₀,hl]

/-- Two intervals suffice.
Any extension starting within twice the radius contributes to one of
two ordinary partition sums. -/
theorem double_interval (hu : ∀ D ∈ C, D.UnitLine) (ha : 0 < a)
    (hf : Continuous φ) (hr : 0 < r) (ht : 0 ≤ t) (hD : D ∈ C)
    {p : ℝ} {F : Finset ℝ} (hF : ∀ x ∈ F, dist p x ≤ 2*r) (hs : D.SeparatedAt t (r/2) F) :
    ∑ x ∈ F, D.weight φ 0 t x ≤ 2 * partitionSum C φ r t := by
  classical
  have hb := partition_bound hu ha hf hr ht D hD
  rw [← Finset.sum_filter_add_sum_filter_not F (fun x => x ≤ p),two_mul]
  apply add_le_add
  · refine hb (p-r) _ ?_ ?_
    · intro x hx
      obtain ⟨hx,hxp⟩ := Finset.mem_filter.mp hx
      have hh := hF x hx
      rw [Real.dist_eq,abs_le] at hh ⊢
      constructor <;> linarith
    exact fun x hx y hy => hs x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
  refine hb (p+r) _ ?_ ?_
  · intro x hx
    obtain ⟨hx,hxp⟩ := Finset.mem_filter.mp hx
    have hh := hF x hx
    rw [Real.dist_eq,abs_le] at hh ⊢
    constructor <;> linarith
  exact fun x hx y hy => hs x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1


end Flows.Anosov.Flow.LeafDistance
