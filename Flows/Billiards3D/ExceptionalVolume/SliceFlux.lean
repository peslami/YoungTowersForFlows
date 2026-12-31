import Flows.Billiards3D.ExceptionalVolume.Slice

/-! # Uniform prefix before localization to one sheet -/

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {μ : Measure (Y × ℝ)}
  {E Q : Set (Y × ℝ)} {S : Set Y} {c C b a K ε h : ℝ}

/-- A lower density on the tested shape and a lower relative volume of
the shape in the containing product box suffice. Take γ = 1 for the box itself. -/
theorem shape_lower {γ l : ℝ} (hc : 0 ≤ c)
    (hl : c * (ν.prod volume).real Q ≤ μ.real Q)
    (hq : γ * (ν.prod volume).real (S ×ˢ Icc l (l+h)) ≤ (ν.prod volume).real Q)
    (hh : 0 ≤ h) :
    (c * γ) * (ν.real S * h) ≤ μ.real Q := by
  rw [measureReal_prod_prod,Real.volume_real_Icc,add_sub_cancel_left,max_eq_left hh] at hq
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hq hc).trans hl

/-- With c already including the shape factor, the choice of prefix
depends on the density bounds, gradient bound, margin constants and target
fraction. The chart, containing box, test and rejected subset come later. -/
theorem sheet_prefix (hc : 0 < c) (hC : 0 ≤ C) (hb : 0 < b) (ha : 0 < a)
    (hK : 0 < K) (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : ℝ, 0 < h →
      ∀ {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {μ : Measure (Y × ℝ)},
      ∀ (S : Set Y) (l u : ℝ) (H : Y → ℝ → ℝ) (E Q : Set (Y × ℝ)),
        MeasurableSet S → ν S ≠ ∞ → MeasurableSet E → 0 < μ.real Q →
        c * (ν.real S * h) ≤ μ.real Q →
        μ.real E ≤ C * (ν.prod volume).real E →
        (∀ y ∈ S, ∀ t ∈ Icc l u, b ≤ |deriv (H y) t|) →
        (∀ y t, (y,t) ∈ E → y ∈ S ∧ t ∈ Icc l u ∧
          |H y t| ≤ K*h*Real.exp (-a*n)) →
        μ.real E < ε * μ.real Q := by
  have hl : Tendsto (fun n : ℕ => (C*2*K/b/c) * Real.exp (-a*n)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).const_mul
        (C*2*K/b/c)
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds he))
  refine ⟨n₀,?_⟩
  intro n h₀ h hh Y _ ν μ S l u H E Q hs hf hm hq hd hu hg ht
  have hv := sheet_product hb (by positivity : 0 ≤ K*h*Real.exp (-a*n)) hs hf hm hg ht
  have hlim := hn n h₀
  have hp := mul_lt_mul_of_pos_right hlim hq
  refine lt_of_le_of_lt (hu.trans (mul_le_mul_of_nonneg_left hv hC)) ?_
  refine lt_of_le_of_lt ?_ hp
  calc
    C * (ν.real S * (2 * (K*h*Real.exp (-a*n)) / b)) =
        (C*2*K/b/c) * Real.exp (-a*n) * (c * (ν.real S * h)) := by
          field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

end Flows.Billiards3D.Section.Polygon
end
