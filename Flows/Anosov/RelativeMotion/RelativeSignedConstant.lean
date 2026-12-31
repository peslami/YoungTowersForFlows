module

public import Flows.Anosov.RelativeMotion.RelativeInvariantConstant

/-! # A common signed density -/

@[expose] public section
open Set Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Visits Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {g : M → ℝ}
    {U : Passage.Box A} {B : MeasuredBox μ U} {V : Volume M} {D : SignedDisk V B} {p : M}
    {P : Parameters A} {ε L : ℝ}

/-- Constancy across the atlas.
Glue the lifted densities and apply ergodicity of the flow. -/
theorem signed_constant (hv : Reference A V) (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Visits.Ergodic A μ)
    (hc : ∀ p : M, ∃ U : Passage.Box A, ∃ B : MeasuredBox μ U, ∃ D : SignedDisk V B,
      p ∈ D.region) :
    ∃ k : ℝ, ∀ U : Passage.Box A, ∀ B : MeasuredBox μ U, ∀ D : SignedDisk V B,
      ∀ᵐ p ∂μ, p ∈ D.region → D.lift p = k := by
  let := A.compact
  let ι := Σ U : Passage.Box A, Σ B : MeasuredBox μ U, SignedDisk V B
  let s (i : ι) := i.2.2.region
  let f (i : ι) := i.2.2.lift
  have hs (p : M) : ∃ i, p ∈ s i := by
    obtain ⟨U,B,D,h⟩ := hc p
    exact ⟨⟨U,B,D⟩,h⟩
  obtain ⟨g,hg,ha⟩ := glue_open (s := s) (f := f) (μ := μ)
    (fun i => i.2.2.open_region) (fun i => i.2.2.measurable_lift)
    (fun i j => i.2.2.agree j.2.2 hv hp) hs
  have hi : ∀ t, ∀ᵐ q ∂μ, g (A.act t q) = g q := by
    apply invariant_local hp
    intro p
    obtain ⟨i,hi⟩ := hs p
    exact SignedDisk.local_invariant (D := i.2.2) hp hi (ha i)
  obtain ⟨k,hk⟩ := invariant_constant he hg hi
  refine ⟨k,?_⟩
  intro U B D
  filter_upwards [hk,ha ⟨U,B,D⟩] with p hp hp' h
  exact (hp' h).symm.trans hp

omit [BorelSpace M] in
/-- Null boundary.
Remove the four edges of the closed disk rectangle. -/
theorem SignedDisk.edges (D : SignedDisk V B) :
    (Icc D.u D.v ×ˢ Icc D.w D.z) =ᵐ[B.m] (Ioo D.u D.v ×ˢ Ioo D.w D.z) := by
  have hi := D.hor.trans (inner_labels U)
  have hj := D.ver.trans (inner_labels U)
  have ha := Icc_subset_Icc D.left.le (le_refl D.v)
  have hb := Icc_subset_Icc D.low.le (le_refl D.z)
  filter_upwards [cell_ae B D.left.le D.low.le hi hj,
    cell_ae B (le_refl _) D.low.le (ha.trans hi) hj,
    cell_ae B D.left.le (le_refl _) hi (hb.trans hj)] with p h₁ h₂ h₃
  simp only [mem_prod,mem_Icc,mem_Ioc,mem_Ioo] at h₁ h₂ h₃ ⊢
  grind

/-- Circuit formula.
Descend to the transverse measure and integrate the constant. -/
theorem SignedDisk.time_constant (D : SignedDisk V B) {k : ℝ}
    (h : ∀ᵐ p ∂μ, p ∈ D.region → D.lift p = k) :
    diskSign V U * (A.coefficients U.b).time D.u D.v D.w D.z =
      k * B.m.real (Icc D.u D.v ×ˢ Icc D.w D.z) := by
  have hi : Ioo D.u D.v ×ˢ Ioo D.w D.z ⊆ ball (0:ℝ × ℝ) U.r := by
    intro x hx
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (mem_ball.mp (D.hor (Ioo_subset_Icc_self hx.1)))
      (mem_ball.mp (D.ver (Ioo_subset_Icc_self hx.2)))
  have ht : D.f =ᵐ[B.m.restrict (Ioo D.u D.v ×ˢ Ioo D.w D.z)] (fun _ => k) := by
    apply ae_from_chart B (measurableSet_Ioo.prod measurableSet_Ioo) hi
    filter_upwards [h] with p hp hp₁ hp₂
    exact (D.lift_eq hp₁.1).symm.trans (hp ⟨hp₁,hp₂⟩)
  rw [← Measure.restrict_congr_set D.edges] at ht
  rw [D.time _ _ _ _ D.left D.low Subset.rfl Subset.rfl,integral_congr_ae ht,
    setIntegral_const,smul_eq_mul,mul_comm]

end Flows.Anosov.Relative
