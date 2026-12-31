import Flows.Billiards3D.Rectangles.Statement

/-! # SmallFactors -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Block
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {H : A.I × A.J → ℝ} {K C D γ a κ e : ℝ}

/-- A single future and past determine both density
factors. With the Q6 representative the error holds pointwise. -/
theorem factors {I : Set A.I} {u : A.I} {m : ℕ}
    (h₁ : A.Q1 H C) (h₆ : A.Q6 H γ D) (hc : 1 ≤ C)
    (hK : C*C ≤ K) (v : A.J)
    (ha : ∀ x ∈ I, ∃ y, Agree (A.orbitAt (x,y)) (A.orbitAt (u,y)) (Icc 0 m))
    (he : D * exp (-γ*m) ≤ K * e^κ) :
    ∃ f : A.I → ℝ, ∃ g : A.J → ℝ, Measurable f ∧ Measurable g ∧
      (∀ x, K⁻¹ ≤ f x ∧ f x ≤ K) ∧ (∀ y, K⁻¹ ≤ g y ∧ g y ≤ K) ∧
      ∀ x ∈ I, ∀ y, |H (x,y) / (f x * g y) - 1| ≤ K * e^κ := by
  obtain ⟨_,_,_,_,hm,hb,_⟩ := h₁
  have hp : 0 < C := zero_lt_one.trans_le hc
  have hC : C ≤ K := (le_mul_of_one_le_right hp.le hc).trans hK
  have hP := hp.trans_le hC
  have hpos (p) := (inv_pos.mpr hp).trans_le (hb p).1
  have lo : K⁻¹ ≤ C⁻¹ := (inv_le_inv₀ hP hp).mpr hC
  refine ⟨fun x => H (x,v)/H (u,v),fun y => H (u,y),
    (hm.comp (measurable_id.prodMk measurable_const)).div_const _,
    hm.comp (measurable_const.prodMk measurable_id),?_,
    fun y => ⟨lo.trans (hb _).1,(hb _).2.trans hC⟩,?_⟩
  · intro x
    simp only [div_eq_mul_inv]
    have h' := (inv_le_inv₀ hp (hpos (u,v))).mpr (hb (u,v)).2
    have h'' := (inv_le_inv₀ (hpos (u,v)) (inv_pos.mpr hp)).mpr (hb (u,v)).1
    rw [inv_inv] at h''
    have hl := (inv_le_inv₀ hP (mul_pos hp hp)).mpr hK
    rw [mul_inv] at hl
    exact ⟨hl.trans (mul_le_mul (hb _).1 h' (by positivity) (hpos _).le),
      (mul_le_mul (hb _).2 h'' (inv_pos.mpr (hpos _)).le hp.le).trans hK⟩
  intro x hx y
  have h := ((h₆ x u m (ha x hx) y v).2.2).trans he
  rwa [div_mul_eq_mul_div,div_div_eq_mul_div]

end Flows.Billiards3D.Section.Block
