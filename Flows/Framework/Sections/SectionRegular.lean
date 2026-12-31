module

public import Flows.Framework.Sections.SectionMixing

/-! # Uniform regularity from the agreement estimates -/

@[expose] public section
open Set Function MeasureTheory Real
open scoped Classical
noncomputable section
namespace Flows.Framework
variable {S X Y : Type*} [MeasurableSpace S]

namespace SectionAgreement
variable {A : SectionAgreement S}

namespace Product
variable {D : A.Product X Y} {f : S → S} {n : ℕ}
    {x z u w : X} {y v y' v' : Y}
variable [MeasurableSpace X] [MeasurableSpace Y] {i : ℕ × ℕ}
    {μ : Measure S} {ν : Measure X} {m : Measure Y}
open Filter Topology
open scoped ENNReal
variable {M : Type*} [MeasurableSpace M] [MetricSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S} {g : S → S} {lam C K L ζ : ℝ}

/-- Estimates in the itinerary metrics. Retain
the pointwise depth property and both branch contractions. -/
structure Rates (D : A.Product X Y) [MetricSpace X] [MetricSpace Y]
    (f : S → S) (lam : ℝ) : Prop where
  positive : 0 < lam
  depth : ∀ x z, x ≠ z → ∃ n : ℕ, dist x z = exp (-lam*n) ∧
    ∀ y, A.agree 0 n (D.point (x,y)) (D.point (z,y))
  inverse : ∀ i, ∀ b : D.Branch f i, ∀ x z, dist (b.back x) (b.back z) ≤ exp (-lam)*dist x z
  past : ∀ i, ∀ b : D.Branch f i, ∀ y v, dist (b.past y) (b.past v) ≤ exp (-lam)*dist y v

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- Rates from agreement. Every first word contains
at least one section step. -/
theorem rates (D : A.Product X Y) (hf : Injective f) (hr : A.Reindexes f) (hl : 0 < lam) :
    let _ := D.futureMetric hl
    let _ := D.pastMetric hl
    D.Rates f lam := by
  intro metricX metricY
  have hs (i : ℕ × ℕ) : exp (-lam*(i.1+1:ℕ)) ≤ exp (-lam) :=
    exp_le_exp.mpr (by
      rw [neg_mul,neg_le_neg_iff]
      exact le_mul_of_one_le_right hl.le (by exact_mod_cast Nat.succ_pos i.1))
  refine ⟨hl,?_,fun i b x z => ((b.contracts hf hr hl).1 x z).trans
    (mul_le_mul_of_nonneg_right (hs i) dist_nonneg),fun i b y v =>
    ((b.contracts hf hr hl).2 y v).trans (mul_le_mul_of_nonneg_right (hs i) dist_nonneg)⟩
  intro x z hx
  obtain ⟨n,hn,he⟩ := D.future_depth hl hx
  exact ⟨n,hn,fun y => (he y n).mpr le_rfl⟩

variable [MetricSpace X] [MetricSpace Y]

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- Pointwise bound in the future distance. Use the
last common index for distinct futures and the diagonal identity otherwise. -/
theorem Rates.lipschitz (r : D.Rates f lam) (hc : 0 ≤ C) {u : X → X → ℝ}
    (hu : ∀ x, u x x = 0)
    (he : ∀ x z (n : ℕ), (∀ y, A.agree 0 n (D.point (x,y)) (D.point (z,y))) →
      u x z ≤ C*exp (-lam*n)) (x z : X) : u x z ≤ C*dist x z := by
  by_cases hx : x = z
  · rw [hx,hu]
    exact mul_nonneg hc dist_nonneg
  obtain ⟨n,hn,hh⟩ := r.depth x z hx
  rw [hn]
  exact he _ _ _ hh

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- Four-point bound in the future distance. At a
coincident future the estimate follows by sending the depth to infinity. -/
theorem Rates.ratio (r : D.Rates f lam) {u : X → X → ℝ}
    (he : ∀ n : ℕ, A.agree 0 n (D.point (x,y)) (D.point (z,y)) →
      u x z ≤ C*exp (-lam*n)) : u x z ≤ C*dist x z := by
  by_cases hx : x = z
  · rw [hx,dist_self,mul_zero]
    apply ge_of_tendsto
      (f := fun n : ℕ => C*exp (-lam*n)) (x := atTop)
    · simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
          (neg_neg_of_pos r.positive))).const_mul C
    apply Eventually.of_forall
    intro n
    subst z
    exact he n (D.forward x y y n)
  obtain ⟨n,hn,hh⟩ := r.depth x z hx
  rw [hn]
  exact he n (hh y)

end Product
end SectionAgreement
end Flows.Framework
