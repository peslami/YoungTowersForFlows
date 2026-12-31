import Flows.Billiards3D.Tiles.JoinTwoPasts

/-! # The displacement condition at a fixed starting future -/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u x v : Plane} {b w : ℝ}

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {F : X → Plane} {G : Y → Plane} {I : Set X} {J : Set Y}
    {δ c D ρ l L : ℝ} {a : X → X → Y → Y → ℝ}

/-- Displacement for the product with two normalized pasts.
The first two coordinates of each triple give the two future coordinates.
The two pasts use separate copies of the same normalized restriction. -/
theorem lower_mass {σ : Measure (X × X × ℝ)} (hσ : σ univ = 1)
    (ht : ∀ᵐ p ∂σ, p.1 ∈ I ∧ p.2.1 ∈ I ∧ increment u b w (F p.1) (F p.2.1))
    (h : SquareBounds (ν.restrict J) G v b δ c D) (hj : MeasurableSet J)
    (hw : 0 < w) (hb : 0 < b) (hd : δ ≤ b) (hr : ρ = w*b)
    (hc : 0 < c) (hl : l ≤ (c/100)^2) (hl' : l ≤ 1/2) (hL : 5 ≤ L)
    (he : ∀ x ∈ I, ∀ t ∈ I, ∀ y ∈ J, ∀ z ∈ J,
      |a x t y z + inner ℝ (F t-F x) (G z-G y)| ≤ ρ/10) :
    let m := (ν J)⁻¹ • ν.restrict J
    ENNReal.ofReal l ≤ (σ.prod (m.prod m))
      {p | l*ρ ≤ |a p.1.1 p.1.2.1 p.2.1 p.2.2| ∧ |a p.1.1 p.1.2.1 p.2.1 p.2.2| ≤ L*ρ} := by
  intro m
  obtain ⟨hs,hv⟩ := opposite_mass h hj hb hd
  have hp := h.positive
  rw [Measure.restrict_apply_univ] at hp
  have : IsFiniteMeasure m := by
    constructor
    unfold m
    rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hp.ne' (measure_ne_top _ _)]
    exact ENNReal.one_lt_top
  have hr' : 0 ≤ ρ := hr.symm ▸ (mul_pos hw hb).le
  have hl'' := ENNReal.ofReal_le_ofReal hl
  rw [sq,ENNReal.ofReal_mul (by positivity)] at hl''
  apply le_trans hl''
  refine past_tests (ν:=m) (P:=fun p y z => l*ρ ≤ |a p.1 p.2.1 y z| ∧
    |a p.1 p.2.1 y z| ≤ L*ρ) hσ hs hv ?_
  filter_upwards [ht] with p hp'
  intro y hy z hz
  obtain ⟨ha,hb'⟩ := increment_circuit hw hb hr hp'.2.2 hy.2 hz.2
    (he _ hp'.1 _ hp'.2.1 _ hy.1 _ hz.1)
  exact ⟨le_trans (mul_le_mul_of_nonneg_right hl' hr') (by linarith only [ha]),
    hb'.trans (mul_le_mul_of_nonneg_right hL hr')⟩

end Flows.Billiards3D.Section
