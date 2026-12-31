module

public import Flows.Anosov.Scales.ScalesStablePower
public import Flows.Anosov.Scales.ScalesOneEnd

/-! # One-sided bounds from transverse proportionality -/

@[expose] public section
open Set Real Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits Equilibrium
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M} {U : Passage.Box A} {I : Set ℝ}
    {c d p q k : ℝ}

/-- One-sided estimate from length comparison.
Use the horizontal length bounds and the vertical power estimate. -/
theorem one_end_of_srb (B : MeasuredBox μ U) (hl : LengthBounds B.ν (labels U))
    (hk₀ : 0 < k)
    (ht : ∀ a b z t : ℝ, a < b → z < t →
      Icc a b ⊆ ball (0:ℝ) U.r → Icc z t ⊆ ball (0:ℝ) U.r →
      |(A.coefficients U.b).time a b z t| = k * B.m.real (Icc a b ×ˢ Icc z t))
    (hi : I ⊆ ball (0:ℝ) U.r) (hj : Icc c d ⊆ ball (0:ℝ) U.r)
    (hJ : Icc p q ⊆ Icc c d) (hpq : p < q) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ Z : Set ℝ, OneEnd U I Z c d p q η := by
  let := B.first
  let := B.second
  have hcd : c < d :=
    ((hJ (left_mem_Icc.mpr hpq.le)).1.trans_lt hpq).trans_le (hJ (right_mem_Icc.mpr hpq.le)).2
  have h₀ := hj.trans (inner_labels U)
  obtain ⟨η,K,hη,hη',hK,hk⟩ := stable_power B.vertical h₀ hcd
  obtain ⟨L,C,hL,hC,hx⟩ := hl
  have hB := B.density.lower
  have hB' := B.density.upper
  have hσ : 0 < B.σ.real (Icc p q) := by
    obtain ⟨_,_,_,_,_,_,_,_,h⟩ := B.vertical
    exact (h _ _ ordConnected_Icc ordConnected_Icc Subset.rfl (hJ.trans h₀)
      (by rw [interior_Icc]; exact nonempty_Ioo.mpr hpq)).1
  refine ⟨η,hη,hη',?_⟩
  intro Z
  refine ⟨k*B.c*L*B.σ.real (Icc p q),by positivity,k*B.C*C*K,by positivity,1,
    zero_lt_one,?_⟩
  intro a b hab hQ _ _
  have hQ' := hQ.trans hi
  have hQ'' := hQ'.trans (inner_labels U)
  obtain ⟨hlow,hup⟩ := hx _ hQ'' ordConnected_Icc measurableSet_Icc
  rw [volume_real_Icc_of_le hab.le] at hlow hup
  constructor
  · refine ⟨p,left_mem_Icc.mpr hpq.le,q,right_mem_Icc.mpr hpq.le,?_⟩
    rw [ht a b p q hab hpq hQ' (hJ.trans hj)]
    have hh := (B.density.rectangle hQ'' (hJ.trans h₀) measurableSet_Icc measurableSet_Icc).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hk₀.le)
    rw [show k*B.c*L*B.σ.real (Icc p q)*(b-a) =
      k*(B.c*(L*(b-a)*B.σ.real (Icc p q))) by ring]
    gcongr
  have hu (z t : ℝ) (hz : z ∈ Icc c d) (ht' : t ∈ Icc c d) (hzt : z < t) :
      |(A.coefficients U.b).time a b z t| ≤ k*B.C*C*K*(b-a)*|t-z|^η := by
    have he : Icc z t ⊆ Icc c d := Icc_subset_Icc hz.1 ht'.2
    rw [ht a b z t hab hzt hQ' (he.trans hj),abs_of_pos (sub_pos.mpr hzt)]
    have hh := (B.density.rectangle hQ'' (he.trans h₀) measurableSet_Icc measurableSet_Icc).2
    refine (mul_le_mul_of_nonneg_left hh hk₀.le).trans ?_
    have hm := mul_le_mul hup (hk z t hzt he) measureReal_nonneg
      (mul_nonneg hC.le (sub_nonneg.mpr hab.le))
    convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hB'.le) hk₀.le using 1
    ring
  intro z hz t ht'
  rcases lt_trichotomy z t with hzt | rfl | htz
  · exact hu z t hz ht' hzt
  · have he := Circulation.Form.reverse_y (A.coefficients U.b) a b z z
    rw [show (A.coefficients U.b).time a b z z = 0 by linarith only [he],
      abs_zero,sub_self,abs_zero,zero_rpow hη.ne',mul_zero]
  rw [Circulation.Form.reverse_y,abs_neg,abs_sub_comm]
  exact hu t z ht' hz htz

end Flows.Anosov.Scales
