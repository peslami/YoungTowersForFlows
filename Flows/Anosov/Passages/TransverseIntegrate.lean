module

public import Flows.Anosov.Passages.TransverseWeight

/-! # Integrated coordinate weights -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Transverse
variable {I J U V : Set ℝ} {β : ℝ} {H : ℝ × ℝ → ℝ}

/-- Integration of a positive weight.
Integrate over a fixed interval of positive finite mass while keeping the other coordinate fixed. -/
theorem Weight.integrate {X : Type} [MetricSpace X] {U : Set X} {H : X × ℝ → ℝ}
    (h : Weight (U ×ˢ J) β H) (hβ : 0 < β)
    {σ : Measure ℝ} [IsFiniteMeasure σ] (hj : MeasurableSet J) (hp : 0 < σ.real J) :
    Weight U β (fun x => ∫ y in J, H (x,y) ∂σ) := by
  have hi (x : X) (hx : x ∈ U) : IntegrableOn (fun y => H (x,y)) J σ := by
    have hm : MapsTo (Prod.mk x) J (U ×ˢ J) := fun _ hy => ⟨hx,hy⟩
    exact (h.pull hβ hm (by intro a b; simp)).integrable σ hβ hj
  obtain ⟨a,b,k,ha,hb,hk,hf,hu⟩ := h
  refine ⟨a*σ.real J,b*σ.real J,k*σ.real J,by positivity,by positivity,by positivity,?_,?_⟩
  · intro x hx
    refine ⟨setIntegral_ge_of_const_le_real hj (measure_ne_top _ _)
      (fun _ hy => (hf _ ⟨hx,hy⟩).1) (hi x hx),?_⟩
    have hc := setIntegral_mono_on (hi x hx) (integrableOn_const (measure_ne_top _ _)) hj
      (fun _ hy => (hf _ ⟨hx,hy⟩).2)
    rwa [setIntegral_const,smul_eq_mul,mul_comm] at hc
  intro x hx y hy
  dsimp only
  rw [← integral_sub (hi x hx) (hi y hy),← Real.norm_eq_abs,mul_right_comm]
  apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
  intro t ht
  simpa [Real.norm_eq_abs] using hu (x,t) ⟨hx,ht⟩ (y,t) ⟨hy,ht⟩

/-- First coordinate density.
Integrate over the second interval and divide by the original mass. -/
def firstWeight (H : ℝ × ℝ → ℝ) (σ : Measure ℝ) (J : Set ℝ) (p x : ℝ) :=
  (∫ y in J, H (x,y) ∂σ) * p⁻¹

/-- Second coordinate density.
Integrate over the first interval and divide by the original mass. -/
def secondWeight (H : ℝ × ℝ → ℝ) (ν : Measure ℝ) (I : Set ℝ) (p y : ℝ) :=
  (∫ x in I, H (x,y) ∂ν) * p⁻¹

/-- Bounds for both coordinate densities.
Use the given normalization on the two enlarged intervals. -/
theorem Weight.coordinates (h : Weight (U ×ˢ V) β H) (hβ : 0 < β)
    {ν σ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {p : ℝ} (hp : 0 < p) (hi : I ⊆ U) (hj : J ⊆ V)
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (hu : 0 < ν.real I) (hv : 0 < σ.real J) :
    Weight U β (firstWeight H σ J p) ∧ Weight V β (secondWeight H ν I p) := by
  have hx : Weight (U ×ˢ J) β H := h.pull hβ (p := id) (prod_mono Subset.rfl hj)
    (fun _ _ => le_rfl)
  have hy : Weight (V ×ˢ I) β (H ∘ Prod.swap) := h.pull hβ
    (fun _ hz => ⟨hi hz.2,hz.1⟩) (by intro x y; simp [Prod.dist_eq,max_comm])
  exact ⟨(hx.integrate hβ hJ hv).mul (Weight.const (inv_pos.mpr hp)),
    (hy.integrate hβ hI hu).mul (Weight.const (inv_pos.mpr hp))⟩

end Flows.Anosov.Transverse
