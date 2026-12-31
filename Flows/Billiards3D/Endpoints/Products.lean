import Flows.Billiards3D.Endpoints.Count

/-! # Uniform bounds for a forward and a reversed product -/

open Set Billiard3D Real MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table}

/-- Absorbing the gain, initial area and normalization. -/
theorem forward_integral (hT : T.FiniteHorizon) (d : Control T)
    (hm : MeasurableSet (realized T)) (hr : ∀ᵐ x ∂T.mu, x ∈ realized T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∫⁻ x, ENNReal.ofReal (forwardProduct T n x) ∂T.mu) ≤ ENNReal.ofReal (C^n) := by
  let a := max 1 ((T.cellMeasure univ)⁻¹ * totalArea T ^ 2)
  let b : ℝ≥0∞ := Fintype.card (options d)
  let g := ENNReal.ofReal (gain d)
  let D := g⁻¹ * (a*b)
  have hg : g ≠ 0 := (ENNReal.ofReal_pos.mpr (gain_pos d)).ne'
  have ha : a < ∞ := by
    exact max_lt ENNReal.one_lt_top (ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (pos_of_ne_zero (Table.cell_ne_zero hT))) (ENNReal.pow_lt_top (totalArea_lt_top _)))
  have hd : D ≠ ∞ := (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_of_ne_zero hg))
    (ENNReal.mul_lt_top ha (ENNReal.natCast_ne_top _).lt_top)).ne
  have hc : 0 < D.toReal + 1 := by positivity
  refine ⟨_,hc,fun n => ?_⟩
  rw [ENNReal.ofReal_pow hc.le]
  refine le_trans (b := D ^ n) ?_ (pow_le_pow_left₀ bot_le ?_ n)
  · cases n with
    | zero =>
      have := Table.isProbabilityMeasure_mu hT
      simp [forwardProduct]
    | succ n =>
      have h := weightedProduct_integral d n hm hr
      have h₁ : g^(n+1) * (∫⁻ x, ENNReal.ofReal (forwardProduct T (n+1) x) ∂T.mu) ≤
          (T.cellMeasure univ)⁻¹ * (totalArea T * directionCost d (n+1)) := by
        rw [← lintegral_const_mul' _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne]
        refine le_trans (lintegral_mono fun x => ?_) h
        rw [weightedProduct,ENNReal.ofReal_mul (pow_pos (gain_pos d) _).le,
          ENNReal.ofReal_pow (gain_pos d).le]
      have h₂ : (T.cellMeasure univ)⁻¹ * (totalArea T * directionCost d (n+1)) ≤
          (a*b)^(n+1) := by
        rw [directionCost,mul_pow]
        have h₃ : (T.cellMeasure univ)⁻¹ * totalArea T ^ 2 ≤ a^(n+1) :=
          (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))
        refine le_trans ?_ (mul_le_mul' h₃ le_rfl)
        unfold b
        exact le_of_eq (by ring)
      have h₄ := pow_ne_zero (n+1) hg
      have h₅ : g^(n+1) ≠ ∞ := (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
      rw [show D = g⁻¹ * (a*b) from rfl,mul_pow,← ENNReal.inv_pow,
        ← ENNReal.mul_le_mul_iff_right h₄ h₅,← mul_assoc,ENNReal.mul_inv_cancel h₄ h₅,one_mul]
      exact h₁.trans h₂
  · exact le_trans (ENNReal.ofReal_toReal hd).symm.le
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))

/-- The two one-sided products on the canonical section.
The current collision is excluded from both. -/
def sectionProduct (T : Table) (n : ℕ) (x : E3 × E3) :=
  forwardProduct T n (flow0 (-offset T) x)

/-- Section reverse. -/
def sectionReverse (T : Table) (n : ℕ) (x : E3 × E3) :=
  forwardProduct T n (T.star (flow0 (-offset T) x))

/-- Section product measurable. -/
theorem sectionProduct_measurable (T : Table) (n : ℕ) : Measurable (sectionProduct T n) :=
  (forwardProduct_measurable _ _).comp (continuous_flow0 _).measurable

/-- Section reverse measurable. -/
theorem sectionReverse_measurable (T : Table) (n : ℕ) : Measurable (sectionReverse T n) :=
  (forwardProduct_measurable _ _).comp (Table.measurable_star.comp (continuous_flow0 _).measurable)

/-- Section product eq. -/
theorem sectionProduct_eq (hT : T.FiniteHorizon) (z : Orbit T) (n : ℕ) :
    sectionProduct T n (z.atSection 0) = ∏ j ∈ Finset.range n, (z.cosine (↑j+1))⁻¹ := by
  rw [sectionProduct,z.shifted hT,flow0_flow0,add_neg_cancel,flow0_zero',forwardProduct_eq]
  simp only [zero_add]

/-- Section reverse eq. -/
theorem sectionReverse_eq (hT : T.FiniteHorizon) (z : Orbit T) (n : ℕ) :
    sectionReverse T n (z.atSection 0) = ∏ j ∈ Finset.range n, (z.rev.cosine (↑j+1))⁻¹ := by
  have he : T.star (z.col 0) = z.rev.col 0 := by simp [Orbit.rev]
  rw [sectionReverse,z.shifted hT,flow0_flow0,add_neg_cancel,flow0_zero',he,forwardProduct_eq]
  simp only [zero_add]

/-- Section integrals of realized. -/
theorem section_integrals_of_realized (hT : T.FiniteHorizon) (d : Control T)
    (hm : MeasurableSet (realized T)) (hr : ∀ᵐ x ∂T.mu, x ∈ realized T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∫⁻ x, ENNReal.ofReal (sectionProduct T n x) ∂T.muFlat (offset T)) ≤ ENNReal.ofReal (C^n) ∧
      (∫⁻ x, ENNReal.ofReal (sectionReverse T n x) ∂T.muFlat (offset T)) ≤ ENNReal.ofReal (C^n) := by
  obtain ⟨C,hC,h⟩ := forward_integral hT d hm hr
  refine ⟨C,hC,fun n => ?_⟩
  rw [Table.muFlat_eq (offset_separation hT) (offset_lt hT),
    lintegral_map (sectionProduct_measurable T n).ennreal_ofReal (continuous_flow0 _).measurable,
    lintegral_map (sectionReverse_measurable T n).ennreal_ofReal (continuous_flow0 _).measurable]
  simp only [sectionProduct,sectionReverse,flow0_flow0,add_neg_cancel,flow0_zero']
  exact ⟨h n,(Table.measurePreserving_star.lintegral_comp
    (forwardProduct_measurable T n).ennreal_ofReal).le.trans (h n)⟩

/-- The symmetric product in Endpoints.
Both representatives are truncated to their positive parts away
from the realized collision states. -/
def sectionBoth (T : Table) (n : ℕ) (x : E3 × E3) :=
  √(max 0 (sectionProduct T n x) * max 0 (sectionReverse T n x))

/-- Section both measurable. -/
theorem sectionBoth_measurable (T : Table) (n : ℕ) : Measurable (sectionBoth T n) :=
  ((measurable_const.max (sectionProduct_measurable T n)).mul
    (measurable_const.max (sectionReverse_measurable T n))).sqrt

/-- Section both eq. -/
theorem sectionBoth_eq (hT : T.FiniteHorizon) (z : Orbit T) (n : ℕ) :
    sectionBoth T n (z.atSection 0) =
      ∏ j ∈ Finset.range n, √((z.cosine (↑j+1) * z.cosine (-(↑j+1)))⁻¹) := by
  have hp (w : Orbit T) : 0 ≤ ∏ j ∈ Finset.range n, (w.cosine (↑j+1))⁻¹ :=
    Finset.prod_nonneg fun j _ => (inv_pos.mpr (w.cosine_pos _)).le
  rw [sectionBoth,sectionProduct_eq hT,sectionReverse_eq hT,
    max_eq_right (hp z),max_eq_right (hp z.rev),← Finset.prod_mul_distrib,
    Real.sqrt_prod _ (fun j _ => mul_nonneg (inv_pos.mpr (z.cosine_pos _)).le
      (inv_pos.mpr (z.rev.cosine_pos _)).le)]
  exact Finset.prod_congr rfl fun j _ => by rw [z.cosine_rev,mul_inv]

/-- Section both le. -/
theorem sectionBoth_le (T : Table) (n : ℕ) (x : E3 × E3) :
    2 * ENNReal.ofReal (sectionBoth T n x) ≤
    ENNReal.ofReal (sectionProduct T n x) + ENNReal.ofReal (sectionReverse T n x) := by
  let a := max 0 (sectionProduct T n x)
  let b := max 0 (sectionReverse T n x)
  have ha : 0 ≤ a := le_max_left _ _
  have hb : 0 ≤ b := le_max_left _ _
  have h : 2 * √(a*b) ≤ a+b := by
    nlinarith only [sq_nonneg (√a-√b),Real.sq_sqrt ha,Real.sq_sqrt hb,
      Real.sqrt_mul ha b]
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add ha hb,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] at h'
  simpa [sectionBoth,a,b] using h'

/-- Combining the two directions with the same constant. -/
theorem both_bound {C : ℝ} {n : ℕ}
    (ha : (∫⁻ x, ENNReal.ofReal (sectionProduct T n x) ∂T.muFlat (offset T)) ≤ ENNReal.ofReal (C^n))
    (hb : (∫⁻ x, ENNReal.ofReal (sectionReverse T n x) ∂T.muFlat (offset T)) ≤ ENNReal.ofReal (C^n)) :
    (∫⁻ x, ENNReal.ofReal (sectionBoth T n x) ∂T.muFlat (offset T)) ≤ ENNReal.ofReal (C^n) := by
  rw [← ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp),
    ← lintegral_const_mul' _ _ (by simp),two_mul]
  refine (lintegral_mono (sectionBoth_le T n)).trans ?_
  rw [lintegral_add_left (sectionProduct_measurable T n).ennreal_ofReal]
  exact add_le_add ha hb

end Flows.Billiards3D.Section.Curvature
