module

public import Flows.Anosov.Sections.SectionTower

/-! # Mean return and normalized suspension -/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {X I : Type} [MeasurableSpace X] [MeasurableSpace I]
    {ν : Measure X} {σ : Measure I} {p : X → I} {τ : I → ℝ} {c : ℝ≥0∞}

/-- The mass of the suspension before normalization is
the integral of the roof over the first marginal. -/
theorem tower_marginal (hp : MeasurePreserving p ν σ) (ht : Measurable τ) :
    (ν.prod volume) (tower univ (τ ∘ p)) = ∫⁻ x, ENNReal.ofReal (τ x) ∂σ := by
  rw [Measure.prod_apply (tower_measurable MeasurableSet.univ (ht.comp hp.measurable)),
    ← hp.map_eq,lintegral_map ht.ennreal_ofReal hp.measurable]
  apply lintegral_congr
  intro x
  have he : Prod.mk x ⁻¹' tower univ (τ ∘ p) = Ico 0 (τ (p x)) := by
    ext t
    simp [tower]
  rw [he,Real.volume_Ico,sub_zero]

/-- The disk mass is the reciprocal mean roof. In particular
the roof is integrable even before using the exponential moment. -/
theorem tower_normalize (hp : MeasurePreserving p ν σ) (ht : Measurable τ)
    (ha : ∀ᵐ x ∂σ, 0 ≤ τ x) (hc : c ≠ 0) (hf : c ≠ ⊤)
    (h : ((c • ν).prod volume) (tower univ (τ ∘ p)) = 1) :
    Integrable τ σ ∧ c = (ENNReal.ofReal (∫ x, τ x ∂σ))⁻¹ := by
  rw [Measure.prod_smul_left,smul_apply,smul_eq_mul,tower_marginal hp ht] at h
  have he : (∫⁻ x, ENNReal.ofReal (τ x) ∂σ) = c⁻¹ := by
    rw [← one_mul (∫⁻ x, ENNReal.ofReal (τ x) ∂σ),← ENNReal.inv_mul_cancel hc hf,
      mul_assoc,h,mul_one]
  have hi : Integrable τ σ :=
    ⟨ht.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal ha).mpr
      (he.trans_lt (ENNReal.inv_lt_top.mpr (pos_of_ne_zero hc)))⟩
  refine ⟨hi,?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi ha,he,inv_inv]

/-- Passing to interval coordinates preserves the whole
suspension measure when the clocks agree almost everywhere. -/
theorem tower_coordinates {Y : Type} [MeasurableSpace Y] {D : Set Y} {m : Measure Y}
    [IsFiniteMeasure m] {f : X → Y} {t : Y → ℝ} {u : X → ℝ}
    (hf : MeasurePreserving f ν (m.restrict D))
    (ht : Measurable t) (he : t ∘ f =ᵐ[ν] u) :
    MeasurePreserving (Prod.map f (id : ℝ → ℝ))
      ((ν.prod volume).restrict (tower univ u))
      ((m.prod volume).restrict (tower D t)) := by
  let F := Prod.map f (id : ℝ → ℝ)
  have hF : Measurable F := hf.measurable.prodMap measurable_id
  have hp : (ν.prod volume).map F = (m.restrict D).prod volume := by
    unfold F
    rw [← Measure.map_prod_map _ _ hf.measurable measurable_id,hf.map_eq,Measure.map_id]
  have hy : F ⁻¹' tower univ t =ᵐ[ν.prod volume] tower univ u := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with z hz
    change t (f z.1) = u z.1 at hz
    simp [tower,F,hz]
  have eq : tower D t = tower univ t ∩ (D ×ˢ univ) := by
    ext z
    simp [tower,and_comm]
  refine ⟨hF,?_⟩
  change ((ν.prod volume).restrict (tower univ u)).map F = _
  rw [eq,← Measure.restrict_restrict (tower_measurable MeasurableSet.univ ht),
    ← Measure.restrict_prod_eq_prod_univ,← hp,Measure.restrict_map hF
      (tower_measurable MeasurableSet.univ ht),Measure.restrict_congr_set hy]

/-- The normalized suspension on interval coordinates
has the same measure as the suspension on the disk. -/
theorem normalized_coordinates {Y : Type} [MeasurableSpace Y] {D : Set Y} {m : Measure Y}
    [IsFiniteMeasure m] {f : X → Y} {t : Y → ℝ}
    (hp : MeasurePreserving p ν σ) (ht : Measurable τ)
    (ha : ∀ᵐ x ∂σ, 0 ≤ τ x) (hc : c ≠ 0) (hb : c ≠ ⊤)
    (hf : MeasurePreserving f (c • ν) (m.restrict D))
    (hm : Measurable t) (he : t ∘ f =ᵐ[c • ν] τ ∘ p)
    (h : (m.prod volume) (tower D t) = 1) :
    Integrable τ σ ∧ c = (ENNReal.ofReal (∫ x, τ x ∂σ))⁻¹ ∧
    MeasurePreserving (Prod.map f (id : ℝ → ℝ))
      ((ENNReal.ofReal (∫ x, τ x ∂σ))⁻¹ •
        (ν.prod volume).restrict (tower univ (τ ∘ p)))
      ((m.prod volume).restrict (tower D t)) := by
  have hu := tower_coordinates hf hm he
  have hi := hu.measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ,Measure.restrict_apply_univ,Measure.restrict_apply_univ,h] at hi
  obtain ⟨h₁,h₂⟩ := tower_normalize hp ht ha hc hb hi
  refine ⟨h₁,h₂,?_⟩
  rw [← h₂,← Measure.restrict_smul,← Measure.prod_smul_left]
  exact hu

end Flows.Anosov.Flow
