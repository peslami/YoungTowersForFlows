module

public import Flows.Anosov.Passages.TransverseScales
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Conversion of scale estimates to power bounds -/

@[expose] public section
open MeasureTheory Set Real
noncomputable section
namespace Flows.Anosov.Transverse
variable {I : Set ℝ} {ν : Measure ℝ} {c x : ℝ}

/-- Dyadic identity.
Write the geometric mass factor as a real power of the dyadic length. -/
theorem half_power (hc : 0 < c) (n : ℕ) :
    ((1/2:ℝ)^n)^(log c/log (1/2)) = c^n := by
  have h : log (1/2) ≠ 0 := (log_neg (by norm_num) (by norm_num)).ne
  rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),mul_comm,
    rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),rpow_def_of_pos (by norm_num : (0:ℝ) < 1/2),
    mul_div_cancel₀ _ h,exp_log hc]

/-- Two bounding powers.
Locate the length ratio between consecutive powers of one half. -/
theorem powers (hc : 0 < c) (hc' : c ≤ 1/2) (hx : 0 < x)
    {n : ℕ} (hl : (1/2:ℝ)^(n+1) < x) (hu : x ≤ (1/2:ℝ)^n) :
    c * x^(log c/log (1/2)) ≤ c^(n+1) ∧
    (1-c)^n ≤ (1-c)⁻¹ * x^(log (1-c)/log (1/2)) := by
  have hp : 0 < 1-c := by linarith
  have hn : log (1/2) < 0 := log_neg (by norm_num) (by norm_num)
  have ha : 0 < log c/log (1/2) :=
    div_pos_of_neg_of_neg (log_neg hc (by linarith)) hn
  have hb : 0 < log (1-c)/log (1/2) :=
    div_pos_of_neg_of_neg (log_neg hp (by linarith)) hn
  constructor
  · have hm := rpow_le_rpow hx.le hu ha.le
    rw [half_power hc] at hm
    rw [pow_succ',mul_le_mul_iff_right₀ hc]
    exact hm
  have hm := rpow_le_rpow (by positivity) hl.le hb.le
  rw [half_power hp,pow_succ'] at hm
  exact (le_inv_mul_iff₀ hp).mpr hm

/-- Power estimates from the quarter bound.
Choose exponents by logarithms of the two geometric mass factors. -/
theorem Quarter.intervalBounds [IsFiniteMeasure ν] (h : Quarter ν I c)
    (hc : 0 < c) (hc' : c ≤ 1/2) (hI : IsCompact I)
    (hp : ∀ Q : Set ℝ, OrdConnected Q → Q ⊆ I → (interior Q).Nonempty → 0 < ν.real Q) :
    IntervalBounds ν I := by
  have hn : log (1/2) < 0 := log_neg (by norm_num) (by norm_num)
  have hb : 0 < 1-c := by linarith
  have hA : 1 ≤ log c/log (1/2) :=
    (le_div_iff_of_neg hn).mpr (by rw [one_mul]; exact log_le_log hc hc')
  have hη : 0 < log (1-c)/log (1/2) :=
    div_pos_of_neg_of_neg (log_neg hb (by linarith)) hn
  refine ⟨_,_,c,(1-c)⁻¹,hA,hη,hc,inv_pos.mpr hb,?_⟩
  intro D Q hD hQ hd hq hw
  have hf : volume Q ≠ ⊤ := measure_ne_top_of_subset hq hI.measure_lt_top.ne
  have hs := length_pos hw (hI.bddBelow.mono (hd.trans hq)) (hI.bddAbove.mono (hd.trans hq))
  have ht := measureReal_mono hd hf
  have hz := hs.trans_le ht
  have hx := div_pos hs hz
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near_of_lt_one hx ((div_le_one hz).mpr ht)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hq' := hp Q hQ hq (hw.mono (interior_mono hd))
  obtain ⟨ha,hb'⟩ := h.scales hc hc' hI hD (hw.mono interior_subset) n hQ hd hq hz hl hu
  obtain ⟨ha',hb''⟩ := powers hc hc' hx hl hu
  exact ⟨hp D hD (hd.trans hq) hw,ha'.trans ((le_div_iff₀ hq').mpr ha),
    ((div_le_iff₀ hq').mpr hb').trans hb''⟩

end Flows.Anosov.Transverse
