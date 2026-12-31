module

public import Flows.Anosov.Passages.TransverseNormalize
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Pointwise normalization on closed intervals -/

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Flows.Anosov.Transverse
variable {I J : Set ℝ} {m : Measure (ℝ × ℝ)} [IsFiniteMeasure m]
    {ν σ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {H : ℝ × ℝ → ℝ} {c C β : ℝ}

/-- Integrate at a fixed label against the opposite
normalized marginal. Its weight cancels exactly. -/
theorem pointwise_integral {p a : ℝ} {f g : ℝ → ℝ} {ξ : Measure ℝ}
    (hp : 0 < p) (ha : 0 < a) (h : a = (∫ x in I, f x ∂ν) * p⁻¹)
    (hi : MeasurableSet I) (hg : Weight I β g) (hβ : 0 < β)
    (he : ξ.restrict I = (ν.restrict I).withDensity (fun x => ENNReal.ofReal (g x))) :
    (∫ x : I, f x * (a * g x)⁻¹ / p ∂ξ.comap Subtype.val) = 1 := by
  rw [integral_subtype_comap hi (fun x => f x * (a * g x)⁻¹ / p),he,
    integral_withDensity_eq_integral_toReal_smul₀
      (hg.integrable ν hβ hi).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x in I, f x * p⁻¹ * a⁻¹ ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hi] with x hx
      have hx' := hg.pos hx
      rw [smul_eq_mul,ENNReal.toReal_ofReal hx'.le]
      field_simp
    _ = 1 := by rw [integral_mul_const,integral_mul_const,← h,mul_inv_cancel₀ ha.ne']

/-- Both marginal identities hold at every
label of the closed intervals, including both endpoints. -/
theorem Density.pointwise (h : Density m ν σ I J H c C)
    (hw : Weight (I ×ˢ J) β H) (hβ : 0 < β)
    (hi : MeasurableSet I) (hj : MeasurableSet J)
    (hu : 0 < ν.real I) (hv : 0 < σ.real J) :
    let p := m.real (I ×ˢ J)
    let f := firstWeight H σ J p
    let g := secondWeight H ν I p
    let F := reweight H f g
    let ξ := (firstMarginal m I J I).comap (Subtype.val : I → ℝ)
    let η := (secondMarginal m I J J).comap (Subtype.val : J → ℝ)
    (∀ x : I, (∫ y : J, F (x,y) / p ∂η) = 1) ∧
    (∀ y : J, (∫ x : I, F (x,y) / p ∂ξ) = 1) := by
  intro p f g F ξ η
  obtain ⟨hp,h₁,h₂⟩ := h.marginals hw hβ Subset.rfl Subset.rfl hi hj hi hj hu hv
  obtain ⟨hf,hg⟩ := hw.coordinates hβ hp Subset.rfl Subset.rfl hi hj hu hv
  constructor
  · intro x
    have eq := pointwise_integral (ν := σ) (ξ := secondMarginal m I J J) (I := J)
      (a := f x) (p := p) (g := g) (f := fun y => H (x,y)) hp (hf.pos x.property) rfl hj hg hβ h₂
    exact eq
  intro y
  have e := pointwise_integral (ν := ν) (ξ := firstMarginal m I J I) (I := I)
    (a := g y) (p := p) (g := f) (f := fun x => H (x,y)) hp (hg.pos y.property) rfl hi hf hβ h₁
  change (∫ x : I, H (x,y) * (f x * g y)⁻¹ / p ∂ξ) = 1
  simp_rw [mul_comm _ (g y)]
  exact e

end Flows.Anosov.Transverse
