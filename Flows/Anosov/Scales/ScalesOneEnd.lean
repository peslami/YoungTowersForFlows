module

public import Flows.Anosov.Scales.ScalesCarryTest

/-! # One-sided circuit estimates -/

@[expose] public section
open Set Metric Real Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A} {V : Volume M} {I Z : Set ℝ}
    {a b c d p q x y η : ℝ}

/-- For Lemma 14.2. One-sided bounds.
Specify the stable intervals for detection and the larger interval for upper bounds. -/
def OneEnd (U : Passage.Box A) (I Z : Set ℝ) (c d p q η : ℝ) :=
  ∃ L > 0, ∃ C > 0, ∃ ε > 0, ∀ a b : ℝ, a < b →
    Icc a b ⊆ I → (Icc a b ∩ Z).Nonempty → b-a < ε →
    (∃ z ∈ Icc p q, ∃ t ∈ Icc p q,
      L * (b-a) ≤ |(A.coefficients U.b).time a b z t|) ∧
    ∀ z ∈ Icc c d, ∀ t ∈ Icc c d,
      |(A.coefficients U.b).time a b z t| ≤ C * (b-a) * |t-z|^η

/-- Short bands.
Stop the expansion at a common positive width. -/
theorem short_band (P : Parameters A) :
    ∃ σ l ε : ℝ, 0 < σ ∧ 0 < l ∧ 0 < ε ∧
      ∀ U ∈ P.s, ∀ a b c d : ℝ, a < b → c < d →
      Icc a b ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r →
      b-a < ε → d-c < σ →
      ∃ n, ∃ Q : Band P n l, Q.U = U ∧ Q.a = a ∧ Q.b = b ∧ Q.c = c ∧ Q.d = d := by
  obtain ⟨σ,hσ,h⟩ := crossing_slice P
  obtain ⟨l,hl,ε,hε,h'⟩ := h 1 zero_lt_one
  refine ⟨σ,l,ε,hσ,hl,hε,?_⟩
  intro U hu a b c d hab hcd hi hj hw hs
  have ht : Icc c d ⊆ ball c σ := by
    intro t hh
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hh.1)]
    exact (sub_le_sub_right hh.2 c).trans_lt hs
  obtain ⟨_,C,ν,_,_,hC,hν,_,hb⟩ := A.strong_rates
  have hg := tendsto_natCast_atTop_atTop.const_mul_atTop hν
  obtain ⟨n,hn⟩ := ((((tendsto_exp_atTop.comp hg).const_mul_atTop hC).const_mul_atTop
    (sub_pos.mpr hab)).eventually (eventually_ge_atTop 1)).exists
  have he : 1 ≤ (b-a) * A.un n (disk U.b (a,c)) :=
    hn.trans (mul_le_mul_of_nonneg_left (hb n _).1 (sub_nonneg.mpr hab.le))
  obtain ⟨k,_,S,R,hS,hI,hJ,hL⟩ := h' U hu a b hab hw hi _ hj c
    (left_mem_Icc.mpr hcd.le) ht a (left_mem_Icc.mpr hab.le) n he
  exact ⟨k,⟨U,R,S,hS,a,b,c,d,hab,hcd,hI,hJ.ge,hi,hj,hL⟩,rfl,rfl,rfl,rfl,rfl⟩

end Flows.Anosov.Scales
