module

public import Flows.Anosov.Scales.ScalesMovements
public import Flows.Anosov.Passages.TransverseRectangles
public import Flows.Anosov.Passages.TransverseIntervals

/-! # Integrating on the two stable intervals -/

@[expose] public section
open Set Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
variable {σ : Measure ℝ} {p q r b L : ℝ}

/-- Stable mass.
Apply the interval power bound at a fixed positive length. -/
theorem stable_mass (hpq : p < q) (hr : 0 < r)
    (hn : σ (Icc p q) = 1) (hσ : IntervalBounds σ (Icc p q)) :
    ∃ b > 0, ∀ i : ℝ, Icc i (i+r) ⊆ Icc p q → b ≤ σ.real (Icc i (i+r)) := by
  obtain ⟨A,_,c,_,_,_,hc,_,h⟩ := hσ
  have hw := sub_pos.mpr hpq
  refine ⟨c*(r/(q-p))^A,by positivity,?_⟩
  intro i hi
  have hi' := lt_add_of_pos_right i hr
  have h' := (h _ _ ordConnected_Icc ordConnected_Icc hi (Subset.rfl)
    (by rw [interior_Icc]; exact nonempty_Ioo.mpr hi')).2.1
  rw [volume_real_Icc_of_le hi'.le,volume_real_Icc_of_le hpq.le,
    add_sub_cancel_left,show σ.real (Icc p q) = 1 by simp [Measure.real,hn],div_one] at h'
  exact h'

/-- Square integral in the stable coordinates.
Use the product measure on two intervals of uniform mass. -/
theorem stable_square [IsFiniteMeasure σ] {i j : ℝ} {f : ℝ × ℝ → ℝ}
    (hb : 0 ≤ b) (hl : 0 ≤ L)
    (hi : b ≤ σ.real (Icc i (i+r))) (hj : b ≤ σ.real (Icc j (j+r)))
    (hf : Integrable (fun z => f z ^ 2) (σ.prod σ))
    (h : ∀ y ∈ Icc i (i+r), ∀ v ∈ Icc j (j+r), L ≤ |f (y,v)|) :
    L^2 * (b*b) ≤ ∫ z, f z ^ 2 ∂σ.prod σ := by
  let D := Icc i (i+r) ×ˢ Icc j (j+r)
  have hm : MeasurableSet D := measurableSet_Icc.prod measurableSet_Icc
  have hD : b*b ≤ (σ.prod σ).real D := by
    unfold D
    rw [measureReal_prod_prod]
    exact mul_le_mul hi hj hb (measureReal_nonneg)
  refine (mul_le_mul_of_nonneg_left hD (sq_nonneg _)).trans ?_
  refine le_trans (setIntegral_ge_of_const_le_real hm (measure_ne_top _ _)
    ?_ hf.integrableOn) ?_
  · intro z hz
    exact (pow_le_pow_left₀ hl (h _ hz.1 _ hz.2) 2).trans_eq (sq_abs _)
  exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun z => sq_nonneg _) hf

end Flows.Anosov.Scales
