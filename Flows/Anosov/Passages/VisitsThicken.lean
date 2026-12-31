module

public import Flows.Anosov.Passages.VisitsDensity
public import Flows.Anosov.Passages.TransverseArcs
public import Flows.Anosov.Passages.VisitsShifted

/-! # Thickening an unstable arc -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open Flow Transverse
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {b : Chart M}
    {Q V T : Set ℝ} {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ}
    {H : ℝ × ℝ → ℝ} {c C : ℝ} {K : ℝ≥0∞}
    [IsFiniteMeasure m] [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {γ : ℝ → M} {f : M → ℝ≥0∞}

/-- Constant factor.
Integrate over a second factor on which the integrand is constant. -/
theorem adjoin {X : Type} [MeasurableSpace X] {ξ : Measure X}
    (τ : Measure ℝ) [SFinite τ] {h : X → ℝ≥0∞} (hh : AEMeasurable h ξ) :
    (∫⁻ z, h z.1 ∂ξ.prod τ) = (∫⁻ x, h x ∂ξ) * τ univ := by
  simpa using lintegral_prod_mul hh
    (aemeasurable_const (μ := τ) (b := (1 : ℝ≥0∞)))

omit [MetricSpace M] [ChartedSpace Space M] [BorelSpace M] in
/-- Integral on the first label.
Separate both transverse masses from the normalized arc integral. -/
theorem first_label (hg : AEMeasurable γ (ν.restrict Q))
    (hf : Measurable f) (hp : ν Q ≠ 0) (σ : Measure ℝ) [IsFiniteMeasure σ]
    (V T : Set ℝ) :
    let L := ((ν.restrict Q).prod (σ.restrict V)).prod (volume.restrict T)
    (∫⁻ z, f (γ z.1.1) ∂L) =
      ν Q * (∫⁻ x, f x ∂arcMeasure ν Q γ) * σ V * volume T := by
  have hh : AEMeasurable (f ∘ γ) (ν.restrict Q) := hf.comp_aemeasurable hg
  have ha := hh.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (ν := σ.restrict V))
  dsimp only
  have hf' : AEMeasurable (fun x => f (γ x)) (ν.restrict Q) := hh
  have ha' : AEMeasurable (fun z : ℝ × ℝ => f (γ z.1)) ((ν.restrict Q).prod (σ.restrict V)) := ha
  rw [adjoin _ ha',adjoin _ hf',Measure.restrict_apply_univ,Measure.restrict_apply_univ,
    arcMeasure,lintegral_smul_measure,smul_eq_mul,lintegral_map' hf.aemeasurable hg,
    ← mul_assoc,ENNReal.mul_inv_cancel hp (measure_ne_top _ _),one_mul]

/-- Thickening for two observables.
Compare two nonnegative functions inside a box. -/
theorem thicken_two {u : M → ℝ≥0∞} (R : Heights A b) (h : InBox μ b m)
    (hd : Density m ν σ R.I R.J H c C)
    (hq : Q ⊆ R.I) (hv : V ⊆ R.J) (hQ : MeasurableSet Q) (hV : MeasurableSet V)
    (hT : MeasurableSet T) (hp : ν Q ≠ 0)
    (ht : MapsTo (shiftHeight (Function.uncurry R.u)) ((Q ×ˢ V) ×ˢ T) b.target)
    (hg : AEMeasurable γ (ν.restrict Q)) (hu' : Measurable u) (hf : Measurable f)
    (hk : ∀ z ∈ (Q ×ˢ V) ×ˢ T, u (γ z.1.1) ≤ K * f (strong R z)) :
    ENNReal.ofReal c * ν Q * σ V * volume T * (∫⁻ x, u x ∂arcMeasure ν Q γ) ≤
      K * ∫⁻ x in strong R '' ((Q ×ˢ V) ×ˢ T), f x ∂μ := by
  let D := (Q ×ˢ V) ×ˢ T
  let L := ((ν.restrict Q).prod (σ.restrict V)).prod (volume.restrict T)
  obtain ⟨g,hm,he⟩ := strong_extension R
  have hD : MeasurableSet D := (hQ.prod hV).prod hT
  have hl : MapsTo Prod.fst D (R.I ×ˢ R.J) := fun _ hz => prod_mono hq hv hz.1
  have he' : EqOn g (strong R) D := fun _ hz => he ⟨hl hz,mem_univ _⟩
  have hu := strong_lower R h hD hl ht hm he'
  have hr := (compare (smaller_density hd hq hv) hQ hV hT).1
  have ha : ∀ᵐ z ∂L, z ∈ D := by
    unfold L
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact ae_restrict_mem hD
  have hb : ENNReal.ofReal c * (∫⁻ z, f (g z) ∂L) ≤
      ∫⁻ x in strong R '' D, f x ∂μ := by
    refine le_trans ?_ (lintegral_mono' hu (le_refl f))
    rw [lintegral_map hf hm]
    have he'' := lintegral_mono' hr (le_refl (fun z => f (g z)))
    rw [lintegral_smul_measure,smul_eq_mul] at he''
    exact he''
  refine le_trans ?_ (mul_le_mul_right hb K)
  have hm' : Measurable (fun z => f (g z)) := hf.comp hm
  rw [mul_left_comm K,← lintegral_const_mul K hm']
  have ha' : (∫⁻ z, u (γ z.1.1) ∂L) ≤ ∫⁻ z, K * f (g z) ∂L := by
    apply lintegral_mono_ae
    filter_upwards [ha] with z hz
    rw [he' hz]
    exact hk z hz
  refine le_trans ?_ (mul_le_mul_right ha' (ENNReal.ofReal c))
  rw [first_label hg hu' hp σ V T]
  exact le_of_eq (by ac_rfl)

/-- Thickening for one observable.
Bound the normalized arc integral after multiplication by the three masses and the density lower bound. -/
theorem thicken (R : Heights A b) (h : InBox μ b m)
    (hd : Density m ν σ R.I R.J H c C)
    (hq : Q ⊆ R.I) (hv : V ⊆ R.J) (hQ : MeasurableSet Q) (hV : MeasurableSet V)
    (hT : MeasurableSet T) (hp : ν Q ≠ 0)
    (ht : MapsTo (shiftHeight (Function.uncurry R.u)) ((Q ×ˢ V) ×ˢ T) b.target)
    (hg : AEMeasurable γ (ν.restrict Q)) (hf : Measurable f)
    (hk : ∀ z ∈ (Q ×ˢ V) ×ˢ T, f (γ z.1.1) ≤ K * f (strong R z)) :
    ENNReal.ofReal c * ν Q * σ V * volume T * (∫⁻ x, f x ∂arcMeasure ν Q γ) ≤
      K * ∫⁻ x in strong R '' ((Q ×ˢ V) ×ˢ T), f x ∂μ :=
  thicken_two R h hd hq hv hQ hV hT hp ht hg hf hf hk

/-- Normalized thickening estimate.
Divide by the three positive finite masses and the lower density constant. -/
theorem thicken_normalized (R : Heights A b) (h : InBox μ b m)
    (hd : Density m ν σ R.I R.J H c C)
    (hq : Q ⊆ R.I) (hv : V ⊆ R.J) (hQ : MeasurableSet Q) (hV : MeasurableSet V)
    (hT : MeasurableSet T) (hp : ν Q ≠ 0)
    (ht : MapsTo (shiftHeight (Function.uncurry R.u)) ((Q ×ˢ V) ×ˢ T) b.target)
    (hg : AEMeasurable γ (ν.restrict Q)) (hf : Measurable f)
    (hk : ∀ z ∈ (Q ×ˢ V) ×ˢ T, f (γ z.1.1) ≤ K * f (strong R z))
    (hv0 : σ V ≠ 0) (ht0 : volume T ≠ 0) (htf : volume T ≠ ⊤) :
    (∫⁻ x, f x ∂arcMeasure ν Q γ) ≤
      K / (ENNReal.ofReal c * ν Q * σ V * volume T) *
        ∫⁻ x in strong R '' ((Q ×ˢ V) ×ˢ T), f x ∂μ := by
  let d := ENNReal.ofReal c * ν Q * σ V * volume T
  have d0 : d ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (ENNReal.ofReal_pos.mpr hd.lower).ne' hp) hv0) ht0
  have dt : d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (measure_ne_top _ _)) htf
  have e := mul_le_mul_right (thicken R h hd hq hv hQ hV hT hp ht hg hf hk) d⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel d0 dt, one_mul, ← mul_assoc, mul_comm d⁻¹ K] at e
  exact e

end Flows.Anosov.Visits
