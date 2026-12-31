import Flows.Billiards3D.Exchange.FiniteSwap
import Flows.Billiards3D.Endpoints.FiniteWindow
import Flows.Billiards3D.Exchange.SwapMeasure

/-! # Exchange on two prescribed finite words -/

open Set Billiard3D Real MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature

variable {T : Table} {z v : Word T} {n : ℕ} {A B : Set ((E3 × E3) × (E3 × E3))}

/-- The normalized endpoint density.
The inverse and the density are used only on the prescribed finite word. -/
def massDensity (w : Orbit T) (n : ℕ) :=
  (T.cellMeasure univ)⁻¹ * ENNReal.ofReal (endDensity w n)

/-- Positions. -/
def positions (w : Orbit T) (n : ℕ) := (w.q (-(n:ℤ)),w.q n)

/-- End formula. -/
structure EndFormula (z : Word T) (n : ℕ) where
  W : E3 × E3 → E3 × E3
  D : E3 × E3 → ℝ≥0∞
  hW : Measurable W
  hD : Measurable D
  chart : (T.muFlat (offset T)).restrict (finiteWindow z n) =
    ((endArea z n).withDensity D).map W
  outside : ∀ y, y ∉ endRange z n → D y = 0
  regular : ∀ᵐ y ∂endArea z n, y ∈ endRange z n →
    ∃ w : Orbit T, Matches z n w ∧ positions w n = y ∧ W y = periodic z (w.col 0) ∧
      D y = massDensity w n

namespace EndFormula
variable (U : EndFormula z n) (V : EndFormula v n)

/-- Read. -/
def read (A : Set ((E3 × E3) × (E3 × E3))) (p : (E3 × E3) × (E3 × E3)) :=
  A.indicator (fun _ => U.D p.1 * V.D p.2) (U.W p.1,V.W p.2)

/-- Read measurable. -/
theorem read_measurable (hA : MeasurableSet A) : Measurable (U.read V A) := by
  have he : U.read V A = ((Prod.map U.W V.W) ⁻¹' A).indicator
      (fun p => U.D p.1 * V.D p.2) := rfl
  rw [he]
  exact ((U.hD.comp measurable_fst).mul (V.hD.comp measurable_snd)).indicator
    ((U.hW.prodMap V.hW) hA)

/-- Read integral. -/
theorem read_integral (hT : T.FiniteHorizon) (hA : MeasurableSet A) :
    ((T.muFlat (offset T)).prod (T.muFlat (offset T)))
        (A ∩ finiteWindow z n ×ˢ finiteWindow v n) =
      ∫⁻ p, U.read V A p ∂(endArea z n).prod (endArea v n) := by
  have := Table.isProbabilityMeasure_muFlat (offset_separation hT) (offset_lt hT) hT
  rw [← Measure.restrict_apply hA,← Measure.prod_restrict]
  exact transport_pair U.hW V.hW U.hD V.hD U.chart V.chart hA

/-- Regular pair. -/
theorem regular_pair :
    ∀ᵐ p ∂(endArea z n).prod (endArea v n),
    p.1 ∈ endRange z n → p.2 ∈ endRange v n →
    ∃ w u : Orbit T, Matches z n w ∧ Matches v n u ∧
      (positions w n,positions u n) = p ∧
      U.W p.1 = periodic z (w.col 0) ∧ V.W p.2 = periodic v (u.col 0) ∧
      U.D p.1 = massDensity w n ∧ V.D p.2 = massDensity u n := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae U.regular,
    Measure.quasiMeasurePreserving_snd.ae V.regular] with p hU hV
  intro h₁ h₂
  obtain ⟨w,hw,hx,he,hD⟩ := hU h₁
  obtain ⟨u,hu,hy,hf,hE⟩ := hV h₂
  exact ⟨w,u,hw,hu,Prod.ext hx hy,he,hf,hD,hE⟩

/-- Read support. -/
theorem read_support {p : (E3 × E3) × (E3 × E3)} (h : U.read V A p ≠ 0) :
    p.1 ∈ endRange z n ∧ p.2 ∈ endRange v n ∧ (U.W p.1,V.W p.2) ∈ A := by
  have hh := mem_of_indicator_ne_zero h
  rw [read,indicator_of_mem hh] at h
  exact ⟨by by_contra he; exact h (by rw [U.outside _ he,zero_mul]),
    by by_contra he; exact h (by rw [V.outside _ he,mul_zero]),hh⟩

end EndFormula

/-- Comparison at fixed source and target words.
The hypotheses involving positions are imposed before the integration. -/
def WordComparison (z v : Word T) (n : ℕ) (K : ℝ)
    (A B : Set ((E3 × E3) × (E3 × E3))) : Prop :=
  ∀ w u : Orbit T, Matches z n w → Matches v n u →
    (periodic z (w.col 0),periodic v (u.col 0)) ∈ A →
    (w.q (-(n:ℤ)),u.q n) ∈ endRange (switched z v) n ∧
    (u.q (-(n:ℤ)),w.q n) ∈ endRange (switched v z) n ∧
    ∀ x y : Orbit T, Matches (switched z v) n x → Matches (switched v z) n y →
      (positions x n,positions y n) = permute (positions w n,positions u n) →
      (periodic (switched z v) (x.col 0),periodic (switched v z) (y.col 0)) ∈ B ∧
      endDensity w n * endDensity u n ≤ K * (endDensity x n * endDensity y n)

variable {K : ℝ}

/-- Mass density le. -/
theorem massDensity_le {w u x y : Orbit T}
    (h : endDensity w n * endDensity u n ≤ K * (endDensity x n * endDensity y n)) :
    massDensity w n * massDensity u n ≤
      ENNReal.ofReal K * (massDensity x n * massDensity y n) := by
  have hl := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (endDensity_pos w n).le,
    ENNReal.ofReal_mul' (mul_pos (endDensity_pos x n) (endDensity_pos y n)).le,
    ENNReal.ofReal_mul (endDensity_pos x n).le] at hl
  unfold massDensity
  rw [mul_mul_mul_comm,mul_mul_mul_comm (T.cellMeasure univ)⁻¹ (ENNReal.ofReal (endDensity x n)),
    mul_left_comm (ENNReal.ofReal K)]
  exact mul_le_mul_right hl _

/-- Exchange on a fixed pair of finite words.
We use the endpoint formulas on all four words. -/
theorem WordComparison.measure (hT : T.FiniteHorizon) (h : WordComparison z v n K A B) (hn : 0 < n)
    (U : EndFormula z n) (V : EndFormula v n) (P : EndFormula (switched z v) n)
    (Q : EndFormula (switched v z) n) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let μ := (T.muFlat (offset T)).prod (T.muFlat (offset T))
    μ (A ∩ finiteWindow z n ×ˢ finiteWindow v n) ≤
      ENNReal.ofReal K * μ (B ∩ finiteWindow (switched z v) n ×ˢ finiteWindow (switched v z) n) := by
  intro μ
  unfold μ
  rw [U.read_integral V hT hA,P.read_integral Q hT hB]
  have hp := permute_area z v hn
  refine transport_bound hp (P.read_measurable Q hB) ?_
  filter_upwards [U.regular_pair V,hp.quasiMeasurePreserving.ae (P.regular_pair Q)] with p hs ht
  by_cases hv : U.read V A p = 0
  · rw [hv]
    exact zero_le
  obtain ⟨ha,hb,hc⟩ := U.read_support V hv
  obtain ⟨w,u,hw,hu,he,h₁,h₂,h₃,h₄⟩ := hs ha hb
  rw [h₁,h₂] at hc
  obtain ⟨hl,hr,hh⟩ := h w u hw hu hc
  rw [← he] at ht
  obtain ⟨x,y,hx,hy,hf,h₅,h₆,h₇,h₈⟩ := ht hl hr
  obtain ⟨hg,hD⟩ := hh x y hx hy hf
  rw [he] at h₅ h₆ h₇ h₈
  rw [EndFormula.read,h₁,h₂,indicator_of_mem hc,h₃,h₄,EndFormula.read,h₅,h₆,
    indicator_of_mem hg,h₇,h₈]
  exact massDensity_le hD

end Flows.Billiards3D.Section.Polygon
