import Flows.Billiards3D.FluxCharts.ChartFluxPair

/-! # Outgoing flux on all measurable parts of a transverse chart -/
open Billiard3D Real MeasureTheory Set Metric
open scoped Topology ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace ChartFlux
variable (F G : Frame) {c : E3} {r : ℝ} {y : Plane}
variable {S : Set (Plane × Plane)} {e : ℝ}

theorem surface_pair (hr : 0 < r) (hs : MeasurableSet S) :
    (sphereArea c r).prod area (pair F G c r '' S) =
      ENNReal.ofReal (r^2) * (area.prod area) (Prod.map (cap F) (cap G) '' S) := by
  let f : E3 → E3 := fun n => c + r • n
  have hm : Measurable f := by unfold f; fun_prop
  have hi : Function.Injective (Prod.map f (id : E3 → E3)) := by
    intro x y he
    exact Prod.ext (smul_right_injective _ hr.ne' (add_left_cancel (congrArg Prod.fst he)))
      (show x.2 = y.2 from (congrArg Prod.snd he : (Prod.map f id x).2 = (Prod.map f id y).2))
  have he : pair F G c r '' S =
      (Prod.map f (id : E3 → E3)) '' (Prod.map (cap F) (cap G) '' S) := by
    rw [image_image]; rfl
  rw [sphereArea,Measure.prod_smul_left,smul_apply,smul_eq_mul]
  congr 1
  have h := Measure.map_prod_map area area hm (measurable_id (α := E3))
  rw [Measure.map_id] at h
  rw [h,Measure.map_apply (hm.prodMap measurable_id) ((pair_emb F G hr).measurableSet_image' hs),
    he,preimage_image_eq _ hi]

theorem out_bounds (hr : 0 < r) (hs : MeasurableSet S)
    (hS : S ⊆ disk ×ˢ disk) (he : ∀ u ∈ S, e ≤ ⟪cap G u.2,cap F u.1⟫) :
    ENNReal.ofReal e * (ENNReal.ofReal (r^2) *
      (ENNReal.ofReal (3/64) * (ENNReal.ofReal (3/64) * volume S))) ≤
        outMeasure c r (pair F G c r '' S) ∧
    outMeasure c r (pair F G c r '' S) ≤ ENNReal.ofReal (r^2) * (3 * (3 * volume S)) := by
  let U := pair F G c r '' S
  have hu := (pair_emb F G (c := c) hr).measurableSet_image' hs
  let ρ := (sphereArea c r).prod area
  let g := fun x : E3 × E3 => ENNReal.ofReal ⟪x.2,r⁻¹ • (x.1-c)⟫
  have h₁ : (∫⁻ _ in U, ENNReal.ofReal e ∂ρ) ≤ ∫⁻ x in U, g x ∂ρ := by
    apply setLIntegral_mono' hu
    rintro _ ⟨x,hx,rfl⟩
    simp only [g,pair,outNormal hr]
    exact ENNReal.ofReal_le_ofReal (he _ hx)
  have h₂ : (∫⁻ x in U, g x ∂ρ) ≤ ∫⁻ _ in U, (1:ℝ≥0∞) ∂ρ := by
    apply setLIntegral_mono' hu
    rintro _ ⟨x,hx,rfl⟩
    simp only [g,pair,outNormal hr]
    apply ENNReal.ofReal_le_one.mpr
    simpa only [cap_unit,mul_one] using real_inner_le_norm (cap G x.2) (cap F x.1)
  have hp : ρ U = ENNReal.ofReal (r^2) * (area.prod area) (Prod.map (cap F) (cap G) '' S) :=
    surface_pair F G hr hs
  rw [setLIntegral_const,hp] at h₁
  rw [setLIntegral_const,hp,one_mul] at h₂
  have ha := areas F G hs hS
  rw [outMeasure,withDensity_apply _ hu]
  exact ⟨(mul_le_mul_right (mul_le_mul_right ha.1 _) _).trans h₁,
    h₂.trans (mul_le_mul_right ha.2 _)⟩

end ChartFlux

end Flows.Billiards3D.Section.Polygon
end
