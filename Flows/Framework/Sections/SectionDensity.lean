module

public import Flows.Framework.Cancellation.PairGauge

/-! # Relative estimates for normalized conditional densities -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
open Boxes
variable {D : Boxes.Data X Y} {Z : Set X} {W : Set (X → ℝ≥0∞)}
    {C α β b r : ℝ} {x z : X} {y v : ℕ → ι}
variable {S : Set (ℕ → ι)} {δ : ℝ}

/-- Conditional density on a section.
Use the restricted past marginal as reference measure.
The quotient is zero on a section of zero conditional mass. -/
def sectionDensity (S : Set (ℕ → ι)) (x : X) (v : ℕ → ι) :=
  V.E.H x v / (V.E.K x).real S

/-- Measurable section density.
The normalizing mass depends measurably on the future. -/
theorem measurable_sectionDensity (hs : MeasurableSet S) :
    Measurable (uncurry (V.sectionDensity S)) :=
  V.E.measurable.div (((V.E.K.measurable_coe hs).ennreal_toReal).comp measurable_fst)

/-- Nonnegative section density.
The lower bound on the joint density is uniform in both coordinates. -/
theorem sectionDensity_nonneg (S : Set (ℕ → ι)) (x : X) (v : ℕ → ι) :
    0 ≤ V.sectionDensity S x v := by
  obtain ⟨L,hL,h⟩ := V.E.bounds
  exact div_nonneg ((inv_pos.mpr hL).le.trans (h x v).1) measureReal_nonneg

/-- Normalized restriction formula.
The real quotient represents precisely the past measure
used in the partial average, including on null sections. -/
theorem sectionDensity_measure (hs : MeasurableSet S) (x : X) :
    (V.E.m.snd.restrict S).withDensity (fun v => ENNReal.ofReal (V.sectionDensity S x v)) =
      pastMeasure (V.E.K x) S := by
  let _ : IsFiniteMeasure (V.E.K x) := ⟨by rw [V.E.normalized]; exact ENNReal.one_lt_top⟩
  by_cases hz : V.E.K x S = 0
  · simp [sectionDensity,Measure.real,hz,pastMeasure,Measure.restrict_eq_zero.mpr hz]
  have hm : Measurable (V.E.H x) :=
    V.E.measurable.comp (measurable_const.prodMk measurable_id)
  have he : (fun v => ENNReal.ofReal (V.sectionDensity S x v)) =
      (V.E.K x S)⁻¹ • (fun v => ENNReal.ofReal (V.E.H x v)) := by
    funext v
    rw [sectionDensity,div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg),
      Measure.real,← ENNReal.toReal_inv,ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hz)]
    rfl
  rw [he,withDensity_smul _ hm.ennreal_ofReal,← restrict_withDensity hs,V.E.conditional]
  rfl

/-- Uniform relative variation.
Divide the Hölder bound by the uniform positive lower bound
for the density at the second future. -/
theorem relative_density :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x z v,
      V.E.H x v ≤ (1 + L * dist x z ^ T.ζ) * V.E.H z v := by
  obtain ⟨K,hK,h⟩ := V.E.bounds
  obtain ⟨A,hA,ha⟩ := V.E.holder
  refine ⟨A*K,by positivity,fun x z v => ?_⟩
  have he := (inv_le_iff_one_le_mul₀ hK).mp (h z v).1
  have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ A * dist x z ^ T.ζ by positivity)
  linarith [(abs_le.mp (ha x z v)).2]

/-- Comparison of normalizing masses.
The same relative estimate holds after restricting the past
to any measurable section. -/
theorem sectionMass_le (hδ : 0 ≤ δ)
    (h : ∀ v, V.E.H x v ≤ (1+δ) * V.E.H z v) :
    (V.E.K x).real S ≤ (1+δ) * (V.E.K z).real S := by
  let _ : IsFiniteMeasure (V.E.K z) := ⟨by rw [V.E.normalized]; exact ENNReal.one_lt_top⟩
  have hm : Measurable (V.E.H z) :=
    V.E.measurable.comp (measurable_const.prodMk measurable_id)
  have he : V.E.K x ≤ ENNReal.ofReal (1+δ) • V.E.K z := by
    rw [V.E.conditional,V.E.conditional]
    refine le_trans (withDensity_mono ?_) (withDensity_smul _ hm.ennreal_ofReal).le
    exact Eventually.of_forall fun v => by
      simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ 1+δ),Pi.smul_apply,smul_eq_mul]
        using ENNReal.ofReal_le_ofReal (h v)
  have ht : V.E.K x S ≤ ENNReal.ofReal (1+δ) * V.E.K z S := he S
  simpa only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ 1+δ)]
    using ENNReal.toReal_mono (by finiteness) ht

/-- Density comparison after normalization.
One factor comes from the pointwise density and the other
from the normalizing mass in the opposite direction. -/
theorem sectionDensity_compare (hδ : 0 ≤ δ)
    (hx : ∀ v, V.E.H x v ≤ (1+δ) * V.E.H z v)
    (hz : ∀ v, V.E.H z v ≤ (1+δ) * V.E.H x v) (v : ℕ → ι) :
    V.sectionDensity S x v ≤ (1+δ)^2 * V.sectionDensity S z v := by
  have hp := V.sectionDensity_nonneg S z v
  by_cases h : (V.E.K x).real S = 0
  · rw [sectionDensity,h,div_zero]
    exact mul_nonneg (sq_nonneg _) hp
  have h₁ := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
  have h₂ : 0 < (V.E.K z).real S := by
    by_contra! hn
    have hi := V.sectionMass_le (S := S) hδ hx
    exact h₁.not_ge (hi.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn))
  obtain ⟨K,hK,hb⟩ := V.E.bounds
  have ht := mul_le_mul (hx v) (V.sectionMass_le (S := S) hδ hz) h₂.le
    (mul_nonneg (by positivity) ((inv_pos.mpr hK).le.trans (hb z v).1))
  rw [sectionDensity,sectionDensity,mul_div_assoc',div_le_div_iff₀ h₁ h₂]
  linarith

/-- Relative loss to the minimum.
The loss is at most twice the relative variation of the
original density, even when that variation exceeds one. -/
theorem minimum_loss {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (h : a ≤ (1+δ)^2 * c) :
    a - min a c ≤ 2 * δ * a := by
  rcases le_total a c with he|he
  · rw [min_eq_left he,sub_self]
    positivity
  rw [min_eq_right he]
  by_cases ht : 1 ≤ 2*δ
  · linarith [mul_le_mul_of_nonneg_right ht ha]
  have hw := mul_le_mul_of_nonneg_left h (show 0 ≤ 1-2*δ by linarith)
  linarith [show 0 ≤ δ^2 * c by positivity,show 0 ≤ δ^3 * c by positivity]

end
end Flows.Framework.YoungStructure.Realization
