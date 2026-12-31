import Flows.Billiards3D.Exchange.Density

/-! # Choose a density with normalized sections at every coordinate -/

open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {H : X × Y → ℝ} {C : ℝ}

/-- Unit masses on almost all coordinate sections.
Both marginals are taken from the same weighted product. -/
theorem sections_ae {f : X × Y → ℝ≥0∞} (hf : Measurable f)
    (hx : ((μ.prod ν).withDensity f).map Prod.fst = μ)
    (hy : ((μ.prod ν).withDensity f).map Prod.snd = ν) :
    (∀ᵐ x ∂μ, (∫⁻ y, f (x,y) ∂ν) = 1) ∧ (∀ᵐ y ∂ν, (∫⁻ x, f (x,y) ∂μ) = 1) := by
  constructor
  · refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf.lintegral_prod_right'
      (measurable_const (a := (1:ℝ≥0∞))) (fun s hs _ => ?_)
    have hh := congrArg (fun m : Measure X => m s) hx
    rw [Measure.map_apply measurable_fst hs,withDensity_apply _ (measurable_fst hs),
      show Prod.fst ⁻¹' s = s ×ˢ (univ : Set Y) from by ext; simp,
      ← Measure.prod_restrict,Measure.restrict_univ,lintegral_prod _ hf.aemeasurable] at hh
    rw [hh,setLIntegral_const,one_mul]
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf.lintegral_prod_left'
    (measurable_const (a := (1:ℝ≥0∞))) (fun s hs _ => ?_)
  have hh := congrArg (fun m : Measure Y => m s) hy
  rw [Measure.map_apply measurable_snd hs,withDensity_apply _ (measurable_snd hs),
    show Prod.snd ⁻¹' s = (univ : Set X) ×ˢ s from by ext; simp,
    ← Measure.prod_restrict,Measure.restrict_univ,lintegral_prod_symm _ hf.aemeasurable] at hh
  rw [hh,setLIntegral_const,one_mul]

omit [IsFiniteMeasure μ] in
/-- Real mass. -/
theorem real_mass {g : X → ℝ} (hg : Measurable g) (hpos : ∀ x, 0 ≤ g x)
    (he : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) = 1) : ∫ x, g x ∂μ = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hpos)
    hg.aestronglyMeasurable,he,ENNReal.toReal_one]

/-- Simultaneous normalization of all sections.
Assign one on the union of the two exceptional strips. -/
theorem normalize (hμ : μ univ = 1) (hν : ν univ = 1)
    (hC : 1 ≤ C) (hH : Measurable H) (hb : ∀ p, C⁻¹ ≤ H p ∧ H p ≤ C)
    (hx : ((μ.prod ν).withDensity (fun p => ENNReal.ofReal (H p))).map Prod.fst = μ)
    (hy : ((μ.prod ν).withDensity (fun p => ENNReal.ofReal (H p))).map Prod.snd = ν) :
    ∃ G : X × Y → ℝ, Measurable G ∧ (∀ p, C⁻¹ ≤ G p ∧ G p ≤ C) ∧
      G =ᵐ[μ.prod ν] H ∧ (∀ x, ∫ y, G (x,y) ∂ν = 1) ∧ (∀ y, ∫ x, G (x,y) ∂μ = 1) := by
  let f := fun p => ENNReal.ofReal (H p)
  have hf : Measurable f := hH.ennreal_ofReal
  let A := {x | (∫⁻ y, f (x,y) ∂ν) = 1}
  let B := {y | (∫⁻ x, f (x,y) ∂μ) = 1}
  have hA : MeasurableSet A := measurableSet_eq_fun hf.lintegral_prod_right' measurable_const
  have hB : MeasurableSet B := measurableSet_eq_fun hf.lintegral_prod_left' measurable_const
  obtain ⟨ha,hb'⟩ := sections_ae hf hx hy
  have hp : ∀ p, 0 ≤ H p :=
    fun p => (inv_nonneg.mpr (zero_le_one.trans hC)).trans (hb p).1
  classical
  let G := (A ×ˢ B).piecewise H (fun _ => 1)
  have eq (p) (h : p ∈ A ×ˢ B) : G p = H p := piecewise_eq_of_mem _ _ _ h
  have one (p) (h : p ∉ A ×ˢ B) : G p = 1 := piecewise_eq_of_notMem _ _ _ h
  refine ⟨G,hH.piecewise (hA.prod hB) measurable_const,?_,?_,?_,?_⟩
  · intro p
    by_cases h : p ∈ A ×ˢ B
    · rw [eq p h]
      exact hb p
    rw [one p h]
    exact ⟨inv_le_one_of_one_le₀ hC,hC⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
      Measure.quasiMeasurePreserving_snd.ae hb'] with p h₁ h₂
    exact eq p ⟨h₁,h₂⟩
  · intro x
    by_cases h : x ∈ A
    · refine (integral_congr_ae (g := fun y => H (x,y)) ?_).trans (real_mass
        (hH.comp (measurable_const.prodMk measurable_id)) (fun y => hp (x,y)) h)
      filter_upwards [hb'] with y hy'
      exact eq _ ⟨h,hy'⟩
    have hg : (fun y => G (x,y)) = fun _ => 1 := funext fun y => one _ (fun h' => h h'.1)
    rw [hg,integral_const,Measure.real,hν,ENNReal.toReal_one,one_smul]
  intro y
  by_cases h : y ∈ B
  · refine (integral_congr_ae (g := fun x => H (x,y)) ?_).trans (real_mass
      (hH.comp (measurable_id.prodMk measurable_const)) (fun x => hp (x,y)) h)
    filter_upwards [ha] with x hx'
    exact eq _ ⟨hx',h⟩
  have hg : (fun x => G (x,y)) = fun _ => 1 := funext fun x => one _ (fun h' => h h'.2)
  rw [hg,integral_const,Measure.real,hμ,ENNReal.toReal_one,one_smul]

end Flows.Billiards3D.Section
