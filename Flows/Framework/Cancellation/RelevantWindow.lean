module

public import Flows.Framework.Cancellation.WidthScale

/-! # The range of relevant increments -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace Flows.Framework
noncomputable section
variable {a β η δ t C M : ℝ}

/-- Strict separation of powers.
A positive gap between the exponents absorbs any fixed
coefficient at sufficiently small positive scales. -/
theorem power_gap (K : ℝ) {p q : ℝ} (h : q < p) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, K * a ^ p < (1/2 : ℝ) * a ^ q := by
  have hd : 0 < p-q := sub_pos.mpr h
  have hc : Continuous (fun x : ℝ => K * x ^ (p-q)) :=
    continuous_const.mul (Real.continuous_rpow_const hd.le)
  have he := (hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
    (gt_mem_nhds (show K * (0 : ℝ) ^ (p-q) < 1/2 by rw [Real.zero_rpow hd.ne']; norm_num))
  filter_upwards [he,self_mem_nhdsWithin] with x hx hx'
  have hpos : 0 < x := hx'
  rw [show x ^ p = x ^ (p-q) * x ^ q by rw [← Real.rpow_add hpos,sub_add_cancel],
    ← mul_assoc]
  exact mul_lt_mul_of_pos_right hx (by positivity)

/-- Exclusion of extreme increments.
Below the lower endpoint use the linear translate bound.
Above the upper endpoint use the uniform bound. The scale
threshold depends only on the constants and the exponents. -/
theorem relevant_window (hc : 0 ≤ C) (hm : 0 ≤ M) (he : 0 < η) (he' : η < 1)
    (hb : 0 < β) (hd : δ < β/2 * min η (1-η)) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0 < t →
      1/2 * a ^ (-η+δ) ≤ M * (t ^ (-η) * min (2*C) (t*(C/a))) →
      a ^ (1+β/2) ≤ t ∧ t ≤ a ^ (1-β/2) := by
  have hl : -η+δ < (1+β/2)*(1-η)-1 := by
    have h := hd.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    linarith
  have hu : -η+δ < (1-β/2)*(-η) := by
    have h := hd.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    linarith
  filter_upwards [power_gap (M*C) hl,power_gap (M*(2*C)) hu,self_mem_nhdsWithin]
    with a h₁ h₂ ha
  have ha' : 0 < a := ha
  intro t ht hr
  constructor
  · by_contra! h
    apply h₁.not_ge
    refine hr.trans ?_
    calc
      _ ≤ M * (t ^ (-η) * (t*(C/a))) := by gcongr; exact min_le_right _ _
      _ = M * (t ^ (1-η) * (C/a)) := by
        rw [Real.rpow_sub ht,Real.rpow_one,Real.rpow_neg ht.le]; ring
      _ ≤ M * ((a ^ (1+β/2)) ^ (1-η) * (C/a)) := by
        gcongr
      _ = _ := by rw [Real.rpow_sub ha',Real.rpow_one,Real.rpow_mul ha'.le]; ring
  · by_contra! h
    apply h₂.not_ge
    refine hr.trans ?_
    rw [Real.rpow_mul ha'.le]
    have hw := Real.rpow_le_rpow_of_nonpos (by positivity) h.le (neg_nonpos.mpr he.le)
    rw [mul_assoc M (2*C),mul_comm (2*C)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hw (min_le_left _ _) (by positivity) (by positivity)) hm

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

variable {η β δ H : ℝ}

/-- Relevant increments for the iterates.
Use a common bound for the square root of the base mass.
The measure, the entry profile and the box family may all
vary with the scale. -/
theorem entry_relevant (hc : 0 ≤ C) (hh : 0 ≤ H) (he : 0 < η) (he' : η < 1)
    (hb : 0 < β) (hd : δ < β/2 * min η (1-η)) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ {B : Boxes.Data X (ℕ → ι)} {v : X → ℝ → ℝ}
      {D α r : ℝ} {m : Measure (X × (ℕ → ι))} [IsFiniteMeasure m],
      Boxes.Geometry ν μ Z weights D α r B → EntryEstimates T v γ C a →
      Real.sqrt (m.real univ) ≤ H → ∀ n i : ℕ, ∀ t : ℝ, 0 < t →
      1/2 * a ^ (-η+δ) ≤ productHeight m (V.entryDifference B v n i η t) →
      a ^ (1+β/2) ≤ t ∧ t ≤ a ^ (1-β/2) := by
  filter_upwards [relevant_window hc hh he he' hb hd,self_mem_nhdsWithin] with a hw ha
  have ha' : 0 < a := ha
  intro B v D α r m _ h hv hm n i t ht hu
  obtain ⟨hf,hg⟩ := V.entryDifference_bounds h hv n i η ht
  exact hw t ht (hu.trans ((HeightBound.product (m := m) hf hg (by positivity)).2.trans
    (mul_le_mul_of_nonneg_right hm (by positivity))))

end
end Flows.Framework.YoungStructure.Realization
