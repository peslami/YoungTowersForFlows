module

public import Flows.Anosov.Visits.VisitsDivide

/-! # Product bounds inside a single chart -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open Flow Transverse
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {b : Chart M}
    {I J T : Set ℝ} {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ}
    {H : ℝ × ℝ → ℝ} {c C K : ℝ}
    [IsFiniteMeasure m] [IsFiniteMeasure ν] [IsFiniteMeasure σ]

/-- Weighted plaque comparisons.
Require the two comparisons only on a common set of full measure. -/
def WeightedVariation (b : Chart M) (D : Set Coordinates) (K : ℝ)
    (G : M → Prop) (P Q U V : M → ℝ) :=
  ∀ p ∈ D, G (b.symm p) → ∀ q ∈ D, G (b.symm q) →
    (q.1.2 = p.1.2 → U (b.symm p) ≤ K * P (b.symm q)) ∧
    (q.1.1 = p.1.1 → V (b.symm p) ≤ K * Q (b.symm q))

omit [ChartedSpace Space M] in
/-- Coordinate exceptional sets.
Pull a set of full measure back to the product. -/
theorem on_coordinates (hb : InBox μ b m) (h : Density m ν σ I J H c C)
    (hi : MeasurableSet I) (hj : MeasurableSet J) (ht : MeasurableSet T)
    (hd : (I ×ˢ J) ×ˢ T ⊆ b.target) {G : M → Prop} (hg : ∀ᵐ x ∂μ, G x) :
    ∀ᵐ z ∂((ν.restrict I).prod (σ.restrict J)).prod (volume.restrict T), G (b.symm z) := by
  let D := (I ×ˢ J) ×ˢ T
  let W := (m.prod volume).restrict D
  have hm : MeasurableSet D := (hi.prod hj).prod ht
  have ha : AEMeasurable b.symm W := (b.symm.continuousOn.mono hd).aemeasurable hm
  have he : W.map b.symm = μ.restrict (b.symm '' D) := transport hb hd hm
  have hg' : ∀ᵐ x ∂W.map b.symm, G x := by rw [he]; exact ae_restrict_of_ae hg
  have hw := ae_iff.mp (ae_of_ae_map ha hg')
  have hz := le_zero_iff.mp (((compare h hi hj ht).1 _).trans_eq hw)
  rw [smul_apply,smul_eq_mul,mul_eq_zero] at hz
  exact ae_iff.mpr (hz.resolve_left (ENNReal.ofReal_pos.mpr h.lower).ne')

omit [ChartedSpace Space M] in
/-- Weighted box estimate.
Apply the complementary coordinate estimate inside a box. -/
theorem weighted_local (hb : InBox μ b m) (h : Density m ν σ I J H c C)
    (hi : MeasurableSet I) (hj : MeasurableSet J) (ht : MeasurableSet T)
    (ht' : volume T ≠ ∞) (hd : (I ×ˢ J) ×ˢ T ⊆ b.target) (hk : 0 < K) :
    ∃ D : ℝ, 0 < D ∧ ∀ P Q U V : M → ℝ, ∀ G : M → Prop, Integrable P μ → Integrable Q μ →
      Integrable (fun x => U x * V x) μ → (∀ x, 0 ≤ P x) → (∀ x, 0 ≤ Q x) →
      (∀ x, 0 ≤ U x) → (∀ x, 0 ≤ V x) → (∀ᵐ x ∂μ, G x) →
      WeightedVariation b ((I ×ˢ J) ×ˢ T) K G P Q U V →
      (∫ x in b.symm '' ((I ×ˢ J) ×ˢ T), U x * V x ∂μ) ≤
        D * (∫ x, P x ∂μ) * ∫ x, Q x ∂μ := by
  let L := ((ν.restrict I).prod (σ.restrict J)).prod (volume.restrict T)
  have : IsFiniteMeasure (volume.restrict T) := ⟨by simpa using ht'.lt_top⟩
  obtain ⟨R,hr,hR⟩ := weighted_divide (ν.restrict I) (σ.restrict J) (volume.restrict T) hk
  have hc := h.lower
  have hC := h.upper
  refine ⟨C*R/c^2,by positivity,?_⟩
  intro P Q U V G hp hq hpq hp' hq' hu hv hg hvar
  obtain ⟨hp₁,hp₂,_⟩ := compare_integral hb h hi hj ht hd hp hp'
  obtain ⟨hq₁,hq₂,_⟩ := compare_integral hb h hi hj ht hd hq hq'
  obtain ⟨hi₁,_,hi₂⟩ := compare_integral hb h hi hj ht hd hpq
    (fun x => mul_nonneg (hu x) (hv x))
  have hm : ∀ᵐ z ∂L, z ∈ (I ×ˢ J) ×ˢ T := by
    rw [show L = ((ν.prod σ).prod volume).restrict ((I ×ˢ J) ×ˢ T) by
      unfold L; rw [Measure.prod_restrict,Measure.prod_restrict]]
    exact ae_restrict_mem ((hi.prod hj).prod ht)
  have hg' := on_coordinates hb h hi hj ht hd hg
  have hx := Measure.ae_ae_of_ae_prod hg'
  have h₁ := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hx)
  have h₂ := Measure.ae_ae_of_ae_prod hx
  have he := hR (P ∘ b.symm) (Q ∘ b.symm) (U ∘ b.symm) (V ∘ b.symm)
    hp₁ hq₁ hi₁ (fun _ => hu _) (fun _ => hv _)
  have hs : (∫ z, U (b.symm z) * V (b.symm z) ∂L) ≤
      R * (∫ z, P (b.symm z) ∂L) * ∫ z, Q (b.symm z) ∂L := by
    apply he
    filter_upwards [hm,hg',
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae h₁),
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae h₂)]
        with z hz gz h₃ h₄
    constructor
    · filter_upwards [ae_restrict_mem hi,h₃] with x hx gx
      filter_upwards [ae_restrict_mem ht,gx] with t ht₁ gt
      exact (hvar z hz gz ((x,z.1.2),t) ⟨⟨hx,hz.1.2⟩,ht₁⟩ gt).1 rfl
    filter_upwards [ae_restrict_mem hj,h₄] with y hy gy
    filter_upwards [ae_restrict_mem ht,gy] with t ht₁ gt
    exact (hvar z hz gz ((z.1.1,y),t) ⟨⟨hz.1.1,hy⟩,ht₁⟩ gt).2 rfl
  refine (hi₂.trans (mul_le_mul_of_nonneg_left hs hC.le)).trans ?_
  have hp₃ : 0 ≤ ∫ z, P (b.symm z) ∂L := integral_nonneg fun _ => hp' _
  have hq₃ : 0 ≤ ∫ z, Q (b.symm z) ∂L := integral_nonneg fun _ => hq' _
  have hp₄ : 0 ≤ ∫ x, P x ∂μ := integral_nonneg fun x => hp' x
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hp₂
    (show 0 ≤ C*R/c^2 by positivity)) hq₂ (mul_nonneg hc.le hq₃) (by positivity))
  field_simp
  exact le_of_eq (by ring)

omit [ChartedSpace Space M] in
/-- Local product estimate.
Bound the integral in the box by the two global integrals. -/
theorem local_product (hb : InBox μ b m) (h : Density m ν σ I J H c C)
    (hi : MeasurableSet I) (hj : MeasurableSet J) (ht : MeasurableSet T)
    (ht' : volume T ≠ ∞) (hd : (I ×ˢ J) ×ˢ T ⊆ b.target) (hk : 0 < K) :
    ∃ D : ℝ, 0 < D ∧ ∀ P Q : M → ℝ, Integrable P μ → Integrable Q μ →
      Integrable (fun x => P x * Q x) μ → (∀ x, 0 ≤ P x) → (∀ x, 0 ≤ Q x) →
      Variation b ((I ×ˢ J) ×ˢ T) K P Q →
      (∫ x in b.symm '' ((I ×ˢ J) ×ˢ T), P x * Q x ∂μ) ≤
        D * (∫ x, P x ∂μ) * ∫ x, Q x ∂μ := by
  obtain ⟨D,hD,hs⟩ := weighted_local hb h hi hj ht ht' hd hk
  refine ⟨D,hD,?_⟩
  intro P Q hp hq hpq hp' hq' hvar
  exact hs P Q P Q (fun _ => True) hp hq hpq hp' hq' hp' hq'
    (ae_of_all _ fun _ => trivial) (fun p hp₁ _ q hq₁ _ => hvar p hp₁ q hq₁)


end Flows.Anosov.Visits
