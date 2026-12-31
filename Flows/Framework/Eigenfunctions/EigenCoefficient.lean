module

public import ErgodicTheory.Spectral.EigenSuspension
public import ErgodicTheory.Spectral.EigenIntegrability
public import Flows.Framework.NaturalExtension.FlowExtension

/-! # Future representation on the natural extension -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Flows.Framework.NaturalExtension
open Past Tower

variable {ι X Y : Type*} [MeasurableSpace ι] [MeasurableSpace X] [MetricSpace X]
    {B : BranchData X Y ι} {q : ι → X → ℝ} {F : X → X} {A : ι → Set X}
    {ν : Measure X} {ζ b : ℝ} (E : NaturalExtension B q F A ν ζ)
    {D : Suspension (X × (ℕ → ι))}
    {f : (X × (ℕ → ι)) × ℝ → ℂ}

/-- Return equation on the future.
Apply the almost-everywhere factorization at both endpoints
of a return before taking the future marginal. -/
theorem future_equation {Z : X × (ℕ → ι) → ℂ} {W phase : X → ℂ}
    (hF : Measurable F) (hp : Measurable phase) (hw : Measurable W)
    (hz : Z =ᵐ[E.m] W ∘ Prod.fst)
    (he : ∀ᵐ p ∂E.m, Z (forward F E.label p) = phase p.1 * Z p) :
    ∀ᵐ x ∂ν, W (F x) = phase x * W x := by
  have hm : MeasurePreserving Prod.fst E.m ν := ⟨measurable_fst,E.marginal⟩
  rw [← hm.map_eq]
  apply (ae_map_iff hm.measurable.aemeasurable
    (measurableSet_eq_fun (hw.comp hF) (hp.mul hw))).mpr
  filter_upwards [hz,E.preserves.quasiMeasurePreserving.ae hz,he] with p h1 h2 h3
  rw [h1,h2] at h3
  exact h3

/-- Vertical representation on the tower.
Restore the normalization after using the fixed-future
representation on almost every vertical interval. -/
theorem vertical_lift {Z : X × (ℕ → ι) → ℂ} {W : X → ℂ}
    (ht : Measurable B.timeS) (hf : Measurable f) (hw : Measurable W)
    (hr : D.r =ᵐ[E.m] (fun p => B.timeS p.1))
    (hz : Z =ᵐ[E.m] W ∘ Prod.fst)
    (hv : ∀ᵐ p ∂E.m, ∀ᵐ s ∂volume.restrict (Ico 0 (D.r p)),
      f (p,s) = Complex.exp (↑(b*s)*Complex.I) * Z p) :
    ∀ᵐ z ∂lift E.m (fun p => B.timeS p.1),
      f z = Complex.exp (↑(b*z.2)*Complex.I) * W z.1.1 := by
  have hm : MeasurableSet {z : (X × (ℕ → ι)) × ℝ |
      f z = Complex.exp (↑(b*z.2)*Complex.I) * W z.1.1} :=
    measurableSet_eq_fun hf
      (((measurable_const.mul measurable_snd).complex_ofReal.mul measurable_const).cexp.mul
        (hw.comp (measurable_fst.comp measurable_fst)))
  apply Measure.ae_smul_measure _ _
  apply (ae_restrict_iff' (measurable_region (ht.comp measurable_fst))).mpr
  simp only [imp_iff_not_or]
  apply (Measure.ae_prod_iff_ae_ae
    ((measurable_region (ht.comp measurable_fst)).compl.union hm)).mpr
  filter_upwards [hr,hz,hv] with p hp he hv'
  rw [hp,he,ae_restrict_iff' measurableSet_Ico] at hv'
  filter_upwards [hv'] with s hs
  exact or_iff_not_imp_left.mpr fun h => hs (not_not.mp h)

/-- Future representation. First take the vertical
coefficient on the full section. The return phase depends only
on the future, so finite past approximation removes the past. -/
theorem eigen_coefficient (hF : Measurable F) (ht : Measurable B.timeS)
    (hi : Integrable B.timeS ν) {c : ℝ} (hc : 0 < c) (hl : ∀ᵐ x ∂ν, c ≤ B.timeS x)
    (hD : MeasurePreserving D.R E.m E.m)
    (hR : D.R =ᵐ[E.m] forward F E.label)
    (hr : D.r =ᵐ[E.m] (fun p => B.timeS p.1))
    (hf : Measurable f) (hm : MemLp f 2 (lift E.m (fun p => B.timeS p.1)))
    (he : ∀ t : ℝ, ∀ᵐ z ∂lift E.m (fun p => B.timeS p.1),
      f (D.flow.act t z) = Complex.exp (↑(b*t)*Complex.I) * f z) :
    ∃ W : X → ℂ, Measurable W ∧ MemLp W 2 ν ∧
      (∀ᵐ z ∂lift E.m (fun p => B.timeS p.1),
        f z = Complex.exp (↑(b*z.2)*Complex.I) * W z.1.1) ∧
      ∀ᵐ x ∂ν, W (F x) = Complex.exp (↑(b*B.timeS x)*Complex.I) * W x := by
  let _ : IsFiniteMeasure E.m := ⟨by rw [← Measure.snd_univ,E.mass]; exact ENNReal.one_lt_top⟩
  obtain ⟨h0,hfin,_⟩ := E.mean ht hi hc hl
  have hmean : (∫⁻ p, ENNReal.ofReal (D.r p) ∂E.m) =
      ∫⁻ p, ENNReal.ofReal (B.timeS p.1) ∂E.m :=
    lintegral_congr_ae (hr.fun_comp ENNReal.ofReal)
  rw [← hmean] at h0 hfin
  rw [← lift_congr hr] at hm he
  obtain ⟨Z,hz,hv,hu⟩ := D.eigen_return hf hfin he hD
  have hZ := eigen_integrability D.measurable D.positive (.of_forall D.lower) h0 hfin hz hm hv
  let phase := fun x => Complex.exp (↑(b*B.timeS x)*Complex.I)
  have hp : Measurable phase :=
    ((measurable_const.mul ht).complex_ofReal.mul measurable_const).cexp
  have hunit : ∀ x, ‖phase x‖ = 1 := fun _ => Complex.norm_exp_ofReal_mul_I _
  have hu' : ∀ᵐ p ∂E.m, Z (forward F E.label p) = phase p.1 * Z p := by
    filter_upwards [hu,hR,hr] with p hu' h₁ h₂
    rw [h₁,h₂] at hu'
    exact hu'
  obtain ⟨W,hw,hw₂,hw'⟩ := E.eigen_future_memLp hp hunit hZ hu'
  exact ⟨W,hw,hw₂,E.vertical_lift ht hf hw hr hw' hv,E.future_equation hF hp hw hw' hu'⟩

end Flows.Framework.NaturalExtension
