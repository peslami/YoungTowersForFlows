module

public import Flows.Anosov.Scales.ScalesStableMass

/-! # Integrating over the triples -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
variable {σ : Measure ℝ} {S : Measure (ℝ × ℝ × ℝ)} {p q r L b : ℝ}

/-- Square lower bound.
Integrate first in the two stable labels and then over the triples. -/
theorem square_lower [IsFiniteMeasure σ] [IsFiniteMeasure S]
    (hS : S univ = 1) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hm : ∀ i : ℝ, Icc i (i+r) ⊆ Icc p q → b ≤ σ.real (Icc i (i+r)))
    {f : (ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ}
    (hf : Integrable (fun z => f z ^ 2) (S.prod (σ.prod σ)))
    (h : ∀ᵐ x ∂S, ∃ i j : ℝ, Icc i (i+r) ⊆ Icc p q ∧ Icc j (j+r) ⊆ Icc p q ∧
      ∀ y ∈ Icc i (i+r), ∀ v ∈ Icc j (j+r), L ≤ |f (x,y,v)|) :
    L^2 * (b*b) ≤ ∫ z, f z ^ 2 ∂S.prod (σ.prod σ) := by
  rw [integral_prod _ hf]
  have hc : ∫ _x, L^2 * (b*b) ∂S = L^2 * (b*b) := by
    simp [integral_const,Measure.real,hS]
  refine hc.symm.trans_le (integral_mono_ae (integrable_const _) hf.integral_prod_left ?_)
  filter_upwards [h,hf.prod_right_ae] with x hx hi
  obtain ⟨i,j,hi',hj',hl⟩ := hx
  exact stable_square (f := fun z => f (x,z)) hb hL (hm i hi') (hm j hj') hi hl

end Flows.Anosov.Scales
