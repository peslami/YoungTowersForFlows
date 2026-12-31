module

public import Flows.Framework.Cancellation.EntryVariation

/-! # Logarithmic length of the first return block -/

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

variable {β η t : ℝ}

/-- Contraction over the logarithmic block.
Choose the coefficient so that the Hölder power of the
contraction is at most the sixth power of the scale. -/
theorem block_sixth {l A : ℝ} (hl : 0 < l) (hl' : l < 1)
    (hg : 0 < γ) (ha : 0 < a) (ha' : a ≤ 1)
    (hA : 6 / (γ * (-Real.log l)) ≤ A) :
    (l ^ ⌈A * Real.log (1/a)⌉₊) ^ γ ≤ a ^ (6 : ℕ) := by
  have hp : 0 < γ * (-Real.log l) := mul_pos hg (neg_pos.mpr (Real.log_neg hl hl'))
  have hq : 0 ≤ Real.log (1/a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; simpa)
  have hb := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hA) hq
  have hn := mul_le_mul_of_nonneg_left (Nat.le_ceil (A * Real.log (1/a))) hp.le
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow (by positivity),
    Real.log_pow,Real.log_pow]
  rw [one_div,Real.log_inv] at hb hn ⊢
  norm_num at hn ⊢
  linarith

/-- Cost of normalizing a relevant increment.
The lower endpoint alone suffices for the inverse square bound. -/
theorem normalization_cost (ha : 0 < a) (ha' : a ≤ 1) (hb : β ≤ 1/4)
    (he : 0 ≤ η) (he' : η ≤ 1) (ht : a ^ (1+β/2) ≤ t) :
    t ^ (-η) ≤ (a^2)⁻¹ := by
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) ht (neg_nonpos.mpr he)).trans ?_
  rw [← Real.rpow_mul ha.le,← Real.rpow_two,← Real.rpow_neg ha.le]
  apply Real.rpow_le_rpow_of_exponent_ge ha ha'
  nlinarith [mul_le_mul_of_nonneg_right hb he]

/-- For Lemma 6.2. Initial variation on the relevant range.
The sixth power absorbs the entry derivative, the normalization
and the fixed constants, leaving the square of the scale. -/
theorem initial_square (hc : 0 ≤ C) (hg : 0 < γ) (hz : γ ≤ T.ζ)
    (hb : β ≤ 1/4) (he : 0 ≤ η) (he' : η ≤ 1) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ {v : X → ℝ → ℝ}, EntryEstimates T v γ C a →
      ∀ A : ℝ, 6 / (γ * (-Real.log T.lam)) ≤ A →
      ∀ t : ℝ, a ^ (1+β/2) ≤ t → ∀ x z : X, ∀ y : ℕ → ι,
      let n := ⌈A * Real.log (1/a)⌉₊
      HeightBound (fun s => V.entryDifference B v n 0 η t (x,y) s -
        V.entryDifference B v n 0 η t (z,y) s) (a^2) := by
  filter_upwards [power_gap (4*(1+T.C)*C) (by norm_num : (2:ℝ) < 3),
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with a hk ha hu
  have ha' : 0 < a := ha
  intro v hv A hA t ht x z y n
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hT : 0 ≤ T.C := zero_le_one.trans T.constant
  have hl := T.distortion.factor
  have hn : (T.lam ^ n) ^ γ ≤ a ^ (6 : ℕ) :=
    block_sixth hl T.distortion.strict hg ha' hu.le hA
  apply (V.initial_difference hv hc ha' hg hz n x z y η hp).mono
  calc
    _ ≤ (a^2)⁻¹ * (2 * (2*(1+T.C)*(C/a)*a^6)) := by
      gcongr
      exact normalization_cost ha' hu.le hb he he' ht
    _ = 4*(1+T.C)*C*a^3 := by field_simp; ring
    _ ≤ a^2 := by
      norm_num [Real.rpow_ofNat] at hk
      linarith [sq_nonneg a]

end
end Flows.Framework.YoungStructure.Realization
