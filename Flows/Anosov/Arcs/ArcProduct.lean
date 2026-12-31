module

public import Flows.Anosov.Arcs.ArcInterior
public import Flows.Anosov.Arcs.ArcProjection
public import Flows.Anosov.Passages.TransverseFormula

/-! # Integration in a thin slab about the unstable origin -/

@[expose] public section
open Flows.Framework Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Arcs
open Flow Transverse
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {P : BorelFlow M} {μ : Measure M} {S : Set Coordinates} {φ : Coordinates → M}
    {ξ : Measure Coordinates} {g : M → ℝ} {H : Coordinates → ℝ}

/-- Integration over the image.
Identify the restriction of the ambient measure as an image measure
before applying the formula to a signed test. -/
theorem read_density (hs : MeasurableSet S) (hc : ContinuousOn φ S)
    (h : ∀ D ⊆ S, MeasurableSet D → μ (φ '' D) = ∫⁻ x in D, ENNReal.ofReal (H x) ∂ξ)
    (hh : Measurable H) (hp : ∀ x ∈ S, 0 ≤ H x) (hg : Measurable g) :
    (∫ p in φ '' S, g p ∂μ) = ∫ z in S, H z * g (φ z) ∂ξ := by
  classical
  let F := S.piecewise φ (fun _ => φ 0)
  have hm : Measurable F := hc.measurable_piecewise continuousOn_const hs
  have he : EqOn F φ S := fun _ hx => piecewise_eq_of_mem S _ _ hx
  let ν := (ξ.restrict S).withDensity (fun z => ENNReal.ofReal (H z))
  have hu : μ.restrict (φ '' S) = ν.map F := by
    ext1 D hd
    rw [Measure.restrict_apply hd,Measure.map_apply hm hd]
    have hd' := hm hd
    have hs' : D ∩ φ '' S = φ '' (F ⁻¹' D ∩ S) := by
      ext p
      constructor
      · rintro ⟨hp',z,hz,rfl⟩
        exact ⟨z,⟨show F z ∈ D from (he hz).symm ▸ hp',hz⟩,rfl⟩
      rintro ⟨z,⟨hz,hz'⟩,rfl⟩
      exact ⟨(he hz') ▸ (show F z ∈ D from hz),mem_image_of_mem _ hz'⟩
    rw [hs',h _ inter_subset_right (hd'.inter hs)]
    unfold ν
    rw [withDensity_apply _ hd',Measure.restrict_restrict hd']
  rw [hu,integral_map hm.aemeasurable hg.aestronglyMeasurable]
  unfold ν
  rw [integral_withDensity_eq_integral_toReal_smul hh.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun hs
  intro z hz
  simp only [ENNReal.toReal_ofReal (hp z hz),smul_eq_mul,he hz]

variable [ChartedSpace Space M] {A : Flow M} {U : Flow.Chart M}
    {m : Measure (ℝ × ℝ)} [IsFiniteMeasure m] {c C : ℝ}

/-- Product integral at the unstable origin.
Translate the height at fixed labels, then use the transverse density
with respect to the two normalized coordinate measures. -/
theorem product_formula (b : Box P) (hp : P.act = A.act) (R : Heights A U)
    (hI : b.I ⊆ R.I) (hJ : b.J ⊆ R.J)
    (ha : ∀ x ∈ b.I, ∀ y ∈ b.J, b.arc x y = R.oU x y)
    (hb : InBox μ U m) (hd : Density m b.ν b.σ b.I b.J b.H c C)
    (ht : MapsTo (shiftHeight (Function.uncurry R.u)) (parameters b) U.target) :
    ProductFormula b μ := by
  rintro g ⟨hgm,G,hgb⟩
  let _ : IsFiniteMeasure b.ν := ⟨b.mass.trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure b.σ := ⟨b.stableMass.trans_lt ENNReal.one_lt_top⟩
  let ξ := (b.ν.prod b.σ).prod (volume : Measure ℝ)
  have hi := b.compact.measurableSet
  have hj := b.stableCompact.measurableSet
  have hs : MeasurableSet (parameters b) := (hi.prod hj).prod measurableSet_Ioo
  have hc := place_continuous b hp
  obtain ⟨K,a,β,ha',hβ,hw,hlo⟩ := b.regular
  have he (D) (hD : D ⊆ parameters b) (hm : MeasurableSet D) :
      μ (place b '' D) = ∫⁻ z in D, ENNReal.ofReal (b.H z.1) ∂ξ := by
    have heq : place b '' D = (fun z : Coordinates => A.act z.2 (R.oU z.1.1 z.1.2)) '' D := by
      apply image_congr
      intro z hz
      unfold place
      rw [hp,ha _ (hD hz).1.1 _ (hD hz).1.2]
    rw [heq,(hb.strong R hm (fun _ hz => prod_mono hI hJ (hD hz).1)).1 (ht.mono_left hD)]
    exact hd.time hi hj hm (fun _ hz => (hD hz).1)
  have hh : Measurable (fun z : Coordinates => b.H z.1) :=
    (hw.continuous hβ.1).measurable.comp measurable_fst
  have hh' : ∀ z ∈ parameters b, 0 ≤ b.H z.1 := fun _ hz => ha'.le.trans (hlo _ hz.1)
  refine (read_density hs hc he hh hh' hgm).trans ?_
  obtain ⟨hn,hm⟩ := marginal_support b
  have heq : ξ.restrict (parameters b) =
      (b.ν.prod b.σ).prod (volume.restrict (Ioo (-b.h) b.h)) := by
    unfold ξ parameters
    rw [← Measure.prod_restrict,← Measure.prod_restrict,
      Measure.restrict_eq_self_of_ae_mem hn,Measure.restrict_eq_self_of_ae_mem hm]
  let F := fun z : Coordinates => b.H z.1 * g (place b z)
  have hu : Integrable F (ξ.restrict (parameters b)) := by
    have hfin : IsFiniteMeasure (ξ.restrict (parameters b)) := by rw [heq]; infer_instance
    refine Integrable.of_bound
      (hh.aemeasurable.mul (hgm.comp_aemeasurable (hc.aemeasurable hs))).aestronglyMeasurable
      (K*G) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,abs_mul,← Real.norm_eq_abs]
    exact mul_le_mul (hw.bound _) (hgb _) (abs_nonneg _) hw.nonneg
  rw [heq] at hu
  change (∫ z, F z ∂ξ.restrict (parameters b)) = _
  rw [heq,integral_prod F hu,integral_prod _ hu.integral_prod_left]

end Flows.Anosov.Arcs
