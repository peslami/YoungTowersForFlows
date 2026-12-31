module

public import Flows.Anosov.Visits.TransverseLengthComparison

/-! # Comparing marginals on inner intervals -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Equilibrium
open Transverse

variable {I J V W : Set ℝ} {ν σ ν' : Measure ℝ} {m : Measure (ℝ × ℝ)}
  {F : ℝ × ℝ → ℝ} {a b : ℝ}

/-- Interval comparison.
Specify uniform upper and lower measure bounds. -/
def IntervalComparison (ν' ν : Measure ℝ) (I : Set ℝ) :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ D ⊆ I, OrdConnected D →
    c * ν.real D ≤ ν'.real D ∧ ν'.real D ≤ C * ν.real D

/-- Ratio estimates.
Transfer interval powers by controlling numerator and denominator. -/
theorem IntervalComparison.bounds (h : IntervalComparison ν' ν I)
    (hg : IntervalBounds ν I) : IntervalBounds ν' I := by
  obtain ⟨c,C,hc,hC,g⟩ := h
  obtain ⟨A,η,k,K,hA,hη,hk,hK,f⟩ := hg
  refine ⟨A,η,c/C*k,C/c*K,hA,hη,by positivity,by positivity,?_⟩
  intro D Q hD hQ hd hq hn
  obtain ⟨hp,h₁,h₂⟩ := f D Q hD hQ hd hq hn
  have hq' := (f Q Q hQ hQ Subset.rfl hq (hn.mono (interior_mono hd))).1
  obtain ⟨h₃,h₄⟩ := g D (hd.trans hq) hD
  obtain ⟨h₅,h₆⟩ := g Q hq hQ
  have hx := (mul_pos hc hq').trans_le h₅
  refine ⟨(mul_pos hc hp).trans_le h₃,?_,?_⟩
  · rw [mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left h₁ (div_pos hc hC).le)
    exact le_trans (le_of_eq (by field_simp))
      (div_le_div₀ measureReal_nonneg h₃ hx h₆)
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (div_pos hC hc).le)
  exact (div_le_div₀ (by positivity) h₄ (by positivity) h₅).trans_eq (by field_simp)

/-- Length estimates.
Transfer two-sided length bounds. -/
theorem IntervalComparison.length (h : IntervalComparison ν' ν I)
    (hg : LengthBounds ν I) : LengthBounds ν' I := by
  obtain ⟨c,C,hc,hC,g⟩ := h
  obtain ⟨k,K,hk,hK,f⟩ := hg
  refine ⟨c*k,C*K,by positivity,by positivity,?_⟩
  intro D hd hD hm
  obtain ⟨h₁,h₂⟩ := f D hd hD hm
  obtain ⟨h₃,h₄⟩ := g D hd hD
  rw [mul_assoc,mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left h₁ hc.le).trans h₃,
    h₄.trans (mul_le_mul_of_nonneg_left h₂ hC.le)⟩

variable [IsFiniteMeasure ν] [IsFiniteMeasure σ]

/-- Both marginals.
Normalize by the full rectangle mass. -/
theorem compare_marginals (h : Density m ν σ V W F a b) (hi : I ⊆ V) (hj : J ⊆ W)
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (hu : 0 < ν.real I) (hv : 0 < σ.real J) :
    IntervalComparison (firstMarginal m I J V) ν V ∧
      IntervalComparison (secondMarginal m I J W) σ W := by
  let p := m.real (I ×ˢ J)
  have ha := h.lower
  have hb := h.upper
  have hp : 0 < p := (mul_pos ha (mul_pos hu hv)).trans_le (h.rectangle hi hj hI hJ).1
  constructor
  · refine ⟨a*σ.real J/p,b*σ.real J/p,by positivity,by positivity,?_⟩
    intro D hd hD
    rw [first_read _ _ _ hd hD.measurableSet]
    obtain ⟨h₁,h₂⟩ := h.rectangle hd hj hD.measurableSet hJ
    exact ⟨(show _ = a * (ν.real D * σ.real J) / p by ring).trans_le
      (div_le_div_of_nonneg_right h₁ hp.le),
      (div_le_div_of_nonneg_right h₂ hp.le).trans_eq (by ring)⟩
  refine ⟨a*ν.real I/p,b*ν.real I/p,by positivity,by positivity,?_⟩
  intro D hd hD
  rw [second_read _ _ _ hd hD.measurableSet]
  obtain ⟨h₁,h₂⟩ := h.rectangle hi hd hI hD.measurableSet
  exact ⟨(show _ = a * (ν.real I * σ.real D) / p by ring).trans_le
    (div_le_div_of_nonneg_right h₁ hp.le),
    (div_le_div_of_nonneg_right h₂ hp.le).trans_eq (by ring)⟩

end Flows.Anosov.Equilibrium
