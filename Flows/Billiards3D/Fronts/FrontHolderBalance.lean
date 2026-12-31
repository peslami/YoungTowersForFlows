import Flows.Billiards3D.Fronts.FrontHolderWidth

/-! # Balancing the collision layer with the decay of flow tests -/

open Billiard3D MeasureTheory Set Filter Metric Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion FlightLayer
variable {T : Table} {h : T.FiniteHorizon} {d g : Phase T → ℝ} {δ α L : ℝ}

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {o : X → Phase T}
    {f : X → ℝ} {N A c W t : ℝ} {k q : Phase T → ℝ}

/-- Choice of width.
The width is independent of the front and the weight. Thus the original
linear dependence on the boundary factor R is retained. -/
theorem layer_balance {R : ℝ} (hR : 1 ≤ R) (hA : 1 ≤ A)
    (hc : 0 < c) (ht : 0 ≤ t) (ha : α ≤ 1) :
    let δ := exp (-c*t/2)
    2*δ^α + 2*A*δ + 3*(R*exp (-c*t))/δ ≤ (5+2*A)*R*exp (-(α*c/2)*t) := by
  intro δ
  have hd : 0 < δ := exp_pos _
  have hs : δ ≤ 1 := exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hc.le) ht) (by norm_num))
  have he : δ^α = exp (-(α*c/2)*t) := by unfold δ; rw [← exp_mul]; congr 1; ring
  have h₁ : δ ≤ δ^α := by simpa using rpow_le_rpow_of_exponent_ge hd hs ha
  have h₂ := le_mul_of_one_le_left (show 0 ≤ δ^α by positivity) hR
  have h₃ := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hR)
  have h₄ := mul_le_mul_of_nonneg_left (h₁.trans h₂) (zero_le_one.trans hA)
  have hj : exp (-c*t) = δ*δ := by unfold δ; rw [← exp_add,add_halves]
  rw [← he,hj,show 3*(R*(δ*δ))/δ = 3*(R*δ) by field_simp]
  linarith only [h₂,h₃,h₄]

/-- Unit Hölder observations.
Use the cutoff bound twice, once for the volume and once after transport. -/
theorem TestBound.unit_holder (h : T.FiniteHorizon) :
    ∃ B > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ {c t : ℝ}, 0 < c → 0 ≤ t →
      ∀ {ν : Measure X} {o : X → Phase T} {f : X → ℝ} {N : ℝ},
      TestBound h ν o f (N*(R*exp (-c*t))) →
      TestBound h ν o (fun _ => 1) (R*exp (-c*t)) →
      ν univ = 1 → Measurable o → AEStronglyMeasurable f ν →
      0 ≤ N → (∀ᵐ x ∂ν, |f x| ≤ N) →
      ∀ {α : ℝ}, 0 < α → α ≤ 1 → ∀ {g : Phase T → ℝ}, HolderControl g α 1 →
      |(∫ x, f x * g (o x) ∂ν) - (∫ x, f x ∂ν) * (∫ p, g p ∂vol h)| ≤
        N * (B*R*exp (-(α*c/2)*t)) := by
  obtain ⟨d,A,hl,he,hA,hm⟩ := cutoff_mass h
  refine ⟨5+2*A,by linarith,?_⟩
  intro R hR c t hc ht ν o f N hw h₁ hn ho hf hN hb α ha ha' g hg
  let δ := exp (-c*t/2)
  have hd : 0 < δ := exp_pos _
  have hs : δ ≤ 1 := exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hc.le) ht) (by norm_num))
  obtain ⟨k,hk,he'⟩ := trim hl he hd hs ha ha' hg
  exact (hw.at_width h₁ hn ho hf hN hb hg ha hk (cutoff_test hl he hd hs) he'
    (hm δ hd hs)).trans (mul_le_mul_of_nonneg_left (layer_balance hR hA hc ht ha') hN)

end Flows.Billiards3D.Front
