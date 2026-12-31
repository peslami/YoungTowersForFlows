module

public import Flows.Framework.Sections.SectionGridReadings

/-! # Two sizes in the small rectangle test -/

@[expose] public section
open Flows.Framework.SectionCube (Tests)

open Real MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Flows.Framework.SectionGrid
open Sizes
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {S : Surface M} {A : Region S}
    {d : ℕ} {K κ e b δ c D C ρ s N β r a : ℝ}
    {U : CoordinatesMap d S K} {X : A.I → Axis d} {Y : A.J → Axis d}
    {u v : Fin d → ℝ} {I : Set A.I} {J : Set A.J} {H : A.I × A.J → ℝ}

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {R : P × Q → M} {T : P → P → Q → Q → ℝ} {L : ℝ}

/-- Positive multiples preserve the limit from above. -/
theorem scale_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r : ℝ => t*r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [mul_zero,id_eq] using (tendsto_const_nhds (x := t)).mul
      (tendsto_id.mono_right (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact mul_pos ht hr

/-- Enlarged cube errors. -/
theorem enlargement (L t : ℝ) (hκ : 0 < κ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, L*(2*r)^(t+κ) ≤ r^(t+κ/2) := by
  filter_upwards [self_mem_nhdsWithin,absorb (L*2^(t+κ))
    (show t+κ/2 < t+κ by linarith)] with r hr h
  change 0 < r at hr
  rwa [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,← mul_assoc]

namespace Region.Inclusion
variable (B : A.Inclusion R T)
include B


/-- The membership scale and the coordinate scale.
The larger membership scale covers the whole chart cube in section
distance. Taking a measurable hull also removes unsupported labels. -/
theorem local_geometry [BorelSpace M] (hS : admissible S ⊆ carrier S)
    (h : U.SmallRectangles R T κ a C L) (hk : 1 ≤ K) (hd : 0 < d)
    (hC : 0 < C) (hL : 0 < L) (hκ : 0 < κ) (hq : A.Density H D) :
    A.LocalGeometry U (κ/2) a (L*2^a + L*(K*d/C)^a) := by
  have hK := zero_lt_one.trans_le hk
  let t := K*d/C
  have ht : 0 < t := by unfold t; positivity
  refine ⟨B.original.trans h.inside,?_⟩
  filter_upwards [self_mem_nhdsWithin,(scale_limit (show (0:ℝ) < 2 by norm_num)).eventually
    (h.tests.and (h.margin hd)),(scale_limit ht).eventually h.tests,
    enlargement L 1 hκ,enlargement L 2 hκ] with e he h₁ h₂ h₃ h₄
  change 0 < e at he
  obtain ⟨⟨E,hE,_,hx⟩,hm⟩ := h₁
  obtain ⟨F,hF,hf,_⟩ := h₂
  let G := (E ∪ F) ∪ B.regularᶜ
  let Z := toMeasurable (area S) G
  have hz : G ⊆ Z := subset_toMeasurable _ _
  refine ⟨Z,measurableSet_toMeasurable _ _,?_,?_,?_⟩
  · have hn : area S B.regularᶜ = 0 := ae_iff.mp B.full
    unfold Z G
    rw [measure_toMeasurable]
    apply (measure_union_le _ _).trans
    rw [hn,add_zero]
    apply (measure_union_le _ _).trans
    apply (add_le_add hE hF).trans
    change ENNReal.ofReal (L*(2*e)^a) + ENNReal.ofReal (L*(t*e)^a) ≤ _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      mul_rpow (by norm_num : (0:ℝ) ≤ 2) he.le,mul_rpow ht.le he.le,
      ← mul_assoc,← mul_assoc,← add_mul]
  · intro x hx y hy hy' hxy
    have hu := B.original hx.1
    have hd' : dist x y ≤ C*(t*e) := by
      unfold t
      rw [← mul_assoc,mul_div_cancel₀ _ hC.ne']
      exact hxy
    exact B.restore ⟨by_contra fun hn => hy' (hz (.inr hn)),
      (hf x ⟨A.inside hx.1,h.inside hu⟩ y hy (fun hn => hx.2 (hz (.inl (.inr hn))))
        (fun hn => hy' (hz (.inl (.inr hn)))) hd').mp hu⟩
  rintro p _ ⟨x,h₅,h₆⟩
  obtain ⟨q,hq',hi⟩ := larger_cube p he
  have hu := B.original h₅.1
  have hsub : interiorCube q (2*e) ⊆ U.target := by
    intro y hy
    refine hm x hu ?_
    rw [Metric.mem_ball]
    exact (cube_dist (by positivity) (hi hy) (hi (hq' h₆))).trans_lt
      (by nlinarith [show 0 < (d:ℝ)*e by positivity])
  exact B.readings hS h hk hq he hq'
    (hx q hsub ⟨x,⟨hu,fun hn => h₅.2 (hz (.inl (.inl hn)))⟩,hq' h₆⟩) h₃ h₄

end Region.Inclusion
end Flows.Framework.SectionGrid
end
