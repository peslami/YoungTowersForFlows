module

public import Flows.Anosov.Sections.SectionShiftedBase
public import Flows.Anosov.Sections.SectionTowerMean

/-! # Realization in the interval coordinates -/

@[expose] public section
open Set MeasureTheory Metric
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow

/-- A measurable embedding preserving measure transports
a measurable inverse to the new coordinates. -/
theorem coordinate_inverse {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [Nonempty X] [StandardBorelSpace X]
    [MeasurableSpace.CountablySeparated Y] [MeasurableEq Y]
    {ν : Measure X} {σ : Measure Y} {μ : Measure Z} {f : X → Y} {F : Y → Z} {G : Z → Y}
    (hf : MeasurePreserving f ν σ) (hi : Function.Injective f)
    (hF : MeasurePreserving F σ μ) (hG : MeasurePreserving G μ σ)
    (hl : G ∘ F =ᵐ[σ] id) (hr : F ∘ G =ᵐ[μ] id) :
    MeasurePreserving (F ∘ f) ν μ ∧ ∃ H : Z → X, MeasurePreserving H μ ν ∧
      H ∘ (F ∘ f) =ᵐ[ν] id ∧ (F ∘ f) ∘ H =ᵐ[μ] id := by
  obtain ⟨g,hg,hgf⟩ := (hf.measurable.measurableEmbedding hi).exists_measurable_extend
    (measurable_id : Measurable (id : X → X)) (fun _ => inferInstance)
  have hgp : MeasurePreserving g σ ν := by
    refine ⟨hg,?_⟩
    rw [← hf.map_eq,Measure.map_map hg hf.measurable,hgf,Measure.map_id]
  have hfg : f ∘ g =ᵐ[σ] id := by
    rw [← hf.map_eq]
    refine (ae_map_iff hf.measurable.aemeasurable
      (measurableSet_eq_fun (hf.measurable.comp hg) measurable_id)).mpr ?_
    exact ae_of_all _ fun x => congrArg f (congrFun hgf x)
  refine ⟨hF.comp hf,g ∘ G,hgp.comp hG,?_,?_⟩
  · filter_upwards [hf.quasiMeasurePreserving.ae hl] with x hx
    exact (congrArg g hx).trans (congrFun hgf x)
  filter_upwards [hG.quasiMeasurePreserving.ae hfg,hr] with z hz hz'
  exact (congrArg F hz).trans hz'

open Adapted Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {m : Measure (ℝ × ℝ)}
    {D : Set (ℝ × ℝ)} {U : Passage.Box A} {T L : ℝ}
    {X I : Type} [MeasurableSpace X] [MeasurableSpace I]
    {ν : Measure X} {σ : Measure I} {p : X → I} {τ : I → ℝ} {f : X → ℝ × ℝ}

/-- Transfer the shifted first return to the
normalized rectangle measure. The label map needs to identify the
two clocks only almost everywhere. -/
theorem DiskReturn.normalized [IsFiniteMeasure μ] [IsFiniteMeasure m]
    [Nonempty X] [StandardBorelSpace X]
    (R : DiskReturn A U.b D) (hi : InBox μ U.b m)
    (hv : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hd : IsCompact D) (hs : D ⊆ closedBall (0:ℝ × ℝ) (2*U.r)) (hn : m D ≠ 0)
    (h : A.Excludes (disk U.b '' D) T) {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (ho : ∀ i ∈ D, ∀ j ∈ D, g i - g j ≤ L) (hl : L < T)
    (hp : MeasurePreserving p ν σ) (ht : Measurable τ) (ha : ∀ᵐ x ∂σ, 0 ≤ τ x)
    (hf : MeasurePreserving f (m D • ν) (m.restrict D))
    (hj : Function.Injective f) (hD : ∀ z, f z ∈ D)
    (hc : ∀ᵐ z ∂m D • ν, R.time (f z) + g (R.label (f z)) - g (f z) = τ (p z)) :
    let d := fun z => A.act (g (f z)) (disk U.b (f z))
    let B := fun z : X × ℝ => A.act z.2 (d z.1)
    let ρ := (ENNReal.ofReal (∫ x, τ x ∂σ))⁻¹ •
      (ν.prod volume).restrict {z | 0 ≤ z.2 ∧ z.2 < τ (p z.1)}
    Integrable τ σ ∧ m D = (ENNReal.ofReal (∫ x, τ x ∂σ))⁻¹ ∧
      MeasurePreserving B ρ μ ∧ ∃ G : M → X × ℝ, MeasurePreserving G μ ρ ∧
        G ∘ B =ᵐ[ρ] id ∧ B ∘ G =ᵐ[μ] id := by
  intro d B ρ
  let t := fun z => R.time z + g (R.label z) - g z
  obtain ⟨F,G,hb,hF,hG,h₁,h₂⟩ := R.suspension hi hv he hd hs hn h hg ho hl
  have hmass := hF.measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ,Measure.restrict_apply_univ,hμ] at hmass
  have hm : Measurable t := (R.times.add (hg.comp R.labels)).sub hg
  obtain ⟨hu,hv',hw⟩ := normalized_coordinates hp ht ha hn (measure_ne_top _ _) hf hm hc hmass
  have hρ : ρ = (ENNReal.ofReal (∫ x, τ x ∂σ))⁻¹ •
      (ν.prod volume).restrict (tower univ (τ ∘ p)) := by
    simp [ρ,tower]
  have hB : B = F ∘ Prod.map f (id : ℝ → ℝ) := by
    funext z
    exact (hb (f z.1,z.2) (hD z.1)).symm
  rw [hρ,hB]
  exact ⟨hu,hv',coordinate_inverse hw (hj.prodMap Function.injective_id) hF hG h₁ h₂⟩

end Flows.Anosov.Flow
