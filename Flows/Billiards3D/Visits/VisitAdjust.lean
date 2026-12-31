import Flows.Billiards3D.Rectangles.Clauses

/-! # VisitAdjust -/

open Billiard3D Real Set
noncomputable section
namespace Flows.Billiards3D.Section.Block
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {C B lam γ c a : ℝ}

/-- Decreasing the rate preserves the prefactor for
both signs of the alignment. -/
theorem Q2.reduce (h : A.Q2 lam C) (hc : 1 ≤ C) (hg : γ ≤ lam) : A.Q2 γ C := by
  have he (n : ℕ) : C*exp (-lam*n) ≤ C*exp (-γ*n) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hg) (by positivity))) (zero_le_one.trans hc)
  constructor
  · intro x y v
    exact ⟨(h.1 x y v).1,fun n => ((h.1 x y v).2 n).trans
      (mul_le_mul_of_nonneg_right (he n) dist_nonneg)⟩
  intro y x v
  exact ⟨(h.2 y x v).1,fun n => ((h.2 y x v).2 n).trans
    (mul_le_mul_of_nonneg_right (he n) dist_nonneg)⟩

/-- Enlarge. -/
theorem Q4.enlarge (h : A.Q4 a lam C) (hb : C ≤ B) : A.Q4 a lam B :=
  fun n hn => (h n hn).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hb (exp_pos _).le))

/-- Adjust. -/
theorem Q5.adjust (h : A.Q5 lam c C) (hc : 1 ≤ C) (hb : C ≤ B) (hg : γ ≤ lam) :
    A.Q5 γ c B := by
  intro n
  have he : C*exp (-lam*n) ≤ B*exp (-γ*n) :=
    mul_le_mul hb (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg hg) (by positivity))) (exp_pos _).le (zero_le_one.trans (hc.trans hb))
  obtain ⟨hr,E,hm,hu,hv,hw⟩ := h n
  exact ⟨fun x y hx => (hr x y hx).trans he,E,hm,
    hu.trans (ENNReal.ofReal_le_ofReal he),hv,hw⟩

end Flows.Billiards3D.Section.Block
