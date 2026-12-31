module

public import Flows.Anosov.Visits.VisitsPast

/-! # Visits before expansion -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open scoped NNReal
variable {K : ℝ≥0} {φ : ℝ → ℝ} {χ : M → ℝ} {x : M} {a T η H C ν : ℝ}

/-- Finiteness from the deficit.
Rule out vanishing along an entire orbit at a positive target rate. -/
theorem finite_of_deficit (hF : Continuous F) (hf : ∀ p, |F p| ≤ B)
    (h₀ : φ 0 = 0) (ha : 0 < a) (hx : deficit A (visits A F χ φ) a x ≠ ∞) :
    improper A F x ≠ ∞ := by
  intro hi
  have hz (s : ℝ) : visits A F χ φ (A.act s x) = 0 := by
    have he : improper A F (A.act s x) = ∞ :=
      Classical.byContradiction fun hn => (finite_shift A hF hf s x).mp hn hi
    simp [visits,reciprocal,he,h₀]
  let D := (deficit A (visits A F χ φ) a x).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have ht := at_duration hx (show 0 ≤ (D+1)/a by positivity)
  have hu : total A (visits A F χ φ) ((D+1)/a) x = 0 := by simp [total,hz]
  rw [hu,mul_div_cancel₀ _ ha.ne',sub_zero] at ht
  exact (lt_add_one D).not_ge ht

variable [MeasurableSpace M] [BorelSpace M]

/-- Cost at the expansion time.
Apply the past comparison at every reference point of finite deficit. -/
theorem Cutoff.before (h : Cutoff K φ) (hχ : Visit χ) (A : Flow M)
    (hh : Framework.HolderControl χ η H) (hF : Framework.HolderControl F η B) (he : 0 < η)
    (hC : 0 ≤ C) (hν : 0 < ν) (h₀ : φ 0 = 0) (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : M, deficit A (visits A F χ φ) a y ≠ ∞ →
      ∀ T : ℝ, improper A F (A.act T x) ≠ ∞ →
      (∀ s ∈ Icc 0 T, dist (A.act s y) (A.act s x) ≤ C*exp (-ν*(T-s))) →
      ∀ u : ℝ, 0 ≤ u → u ≤ T → total A (visits A F χ φ) u y -
        total A (visits A F χ φ) u x ≤ loss A F D (A.act T x) := by
  obtain ⟨D,hD,hd⟩ := h.past hχ A hh hF he hC hν
  refine ⟨D,hD,?_⟩
  intro x y hy T hx ht u hu hut
  have hy' := finite_of_deficit (hF.continuous he) (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) h₀ ha hy
  have hs (s : ℝ) (hs : s ∈ Icc 0 T) :
      dist (A.act (-s) (A.act T y)) (A.act (-s) (A.act T x)) ≤ C * exp (-ν*s) := by
    have hr := ht (T-s) ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
    rw [A.add,A.add,show -s+T = T-s by ring]
    rwa [sub_sub_cancel] at hr
  have hv := hd _ _ ((finite_shift A (hF.continuous he) (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) T y).mpr hy')
    hx T hs u ⟨hu,hut⟩
  simpa only [A.add,neg_add_cancel,A.zero] using hv


end Flows.Anosov.Visits
