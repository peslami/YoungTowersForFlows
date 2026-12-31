module

public import Flows.Anosov.Sections.SectionDiskReturn

/-! # Embedding the disk return -/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure X} {μ : Measure Y}
    {f : X → Y} {p : ℝ≥0∞} {R : Y → Y} {F : X → X} {D : Set Y}

/-- Return in embedded coordinates and divide out the
mass of the disk. The return equation is only needed on its domain. -/
theorem lift_return (hi : MeasurableEmbedding f) (hf : MeasurePreserving f (p • ν) μ)
    (hp : p ≠ 0) (ht : p ≠ ⊤) (hr : MeasurePreserving R μ μ)
    (hd : ∀ᵐ z ∂μ, z ∈ D) (hm : Measurable F)
    (he : ∀ z, f z ∈ D → f (F z) = R (f z)) :
    MeasurePreserving F ν ν ∧ ∀ᵐ z ∂ν, f z ∈ D := by
  have ha := hf.quasiMeasurePreserving.ae hd
  have hh : f ∘ F =ᵐ[p • ν] R ∘ f := ha.mono he
  have hl : MeasurePreserving F (p • ν) (p • ν) := by
    refine ⟨hm,hi.map_injective ?_⟩
    rw [Measure.map_map hi.measurable hm,Measure.map_congr hh,
      (hr.comp hf).map_eq,hf.map_eq]
  have hv := hl.smul_measure p⁻¹
  have hu := Measure.ae_smul_measure ha p⁻¹
  rw [smul_smul,ENNReal.inv_mul_cancel hp ht,one_smul] at hv hu
  exact ⟨hv,hu⟩

variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {I J : Set ℝ}

/-- Extend the two coordinates of a disk return on
the product of interval subtypes. Take the chosen pair off its domain. -/
theorem DiskReturn.coordinates (R : DiskReturn A b (I ×ˢ J)) (a : I) (d : J) :
    let f := Prod.map (Subtype.val : I → ℝ) (Subtype.val : J → ℝ)
    ∃ F : I × J → I × J, Measurable F ∧
      (∀ z, f z ∈ R.domain → f (F z) = R.label (f z)) ∧
      ∀ z, f z ∉ R.domain → F z = (a,d) := by
  classical
  intro f
  have hf : Measurable f := (measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd)
  let g := (f ⁻¹' R.domain).piecewise (R.label ∘ f) (fun _ => f (a,d))
  have hg : Measurable g := (R.labels.comp hf).piecewise (R.borel.preimage hf) measurable_const
  have he (z) (hz : f z ∈ R.domain) : g z = R.label (f z) :=
    piecewise_eq_of_mem _ _ _ (show z ∈ f ⁻¹' R.domain from hz)
  have hn (z) (hz : f z ∉ R.domain) : g z = f (a,d) :=
    piecewise_eq_of_notMem _ _ _ (show z ∉ f ⁻¹' R.domain from hz)
  have h (z) : g z ∈ I ×ˢ J := by
    by_cases hz : f z ∈ R.domain
    · rw [he _ hz]
      exact (R.visits _ hz).1
    rw [hn _ hz]
    exact ⟨a.property,d.property⟩
  refine ⟨fun z => (⟨(g z).1,(h z).1⟩,⟨(g z).2,(h z).2⟩),
    hg.fst.subtype_mk.prodMk hg.snd.subtype_mk,he,?_⟩
  intro z hz
  exact Prod.ext (Subtype.ext (congrArg Prod.fst (hn z hz)))
    (Subtype.ext (congrArg Prod.snd (hn z hz)))

end Flows.Anosov.Flow
