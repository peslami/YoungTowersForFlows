module

public import Flows.Anosov.Plante.PlanteSurfaceReturn

/-! # Derivative of the section return -/

@[expose] public section
open Manifold Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral} {b : Chart M} {i : ι} {p : M}
open Adapted

/-- Vertical generator.
Differentiate the adapted coordinate identity along an orbit. -/
theorem vertical_coordinate (hb : A.Adapted b) (hp : p ∈ b.source) :
    (chartVector b p (A.X p)).1 = 0 := by
  have h := hb.right (b.map_source hp) (0,1)
  rw [hb.vertical (u := (b p).1) (t := (b p).2) (b.map_source hp),b.left_inv hp] at h
  exact congrArg Prod.fst h

/-- Removal of the flow direction.
The horizontal projection annihilates the generator. -/
theorem drop_time (hb : A.Adapted b) (hp : p ∈ b.source)
    (v : TangentSpace I₃ p) (r : ℝ) :
    (chartVector b p (v-r • A.X p)).1 = (chartVector b p v).1 := by
  have he : chartVector b p (v-r • A.X p) = chartVector b p v - r • chartVector b p (A.X p) := by
    unfold chartVector
    rw [map_sub,map_smul]
    rfl
  rw [he,Prod.fst_sub,Prod.smul_fst,vertical_coordinate hb hp,smul_zero,sub_zero]

/-- Projection to the strong plane.
Remove the generator component without changing the horizontal coordinates. -/
theorem project_vector (hb : A.Adapted b) (hp : p ∈ b.source)
    (v : TangentSpace I₃ p) (t : ℝ) :
    ∃ w : TangentSpace I₃ p, A.θ p w = 0 ∧ (chartVector b p w).1 = (chartVector b p v).1 ∧
    ∀ c : Chart M, A.Adapted c → A.act t p ∈ c.source →
      (chartVector c (A.act t p) (mfderiv I₃ I₃ (A.act t) p w)).1 =
        (chartVector c (A.act t p) (mfderiv I₃ I₃ (A.act t) p v)).1 := by
  refine ⟨v-A.θ p v • A.X p,?_,?_,?_⟩
  · rw [map_sub,map_smul,A.θ_X,smul_eq_mul,mul_one,sub_self]
  · exact drop_time hb hp _ _
  intro c hc hq
  rw [map_sub,map_smul,A.generator_invariant]
  exact drop_time hc hq _ _

section
open Transverse
variable (d e : G.Transverse) (n : ℤ) {u : ℝ × ℝ}

/-- Horizontal derivative of the parametrization.
Differentiate the chart identity on the slice. -/
theorem Transverse.point_deriv (hu : u ∈ d.domain) (v : ℝ × ℝ) :
    (chartVector d.box (d.point u).val
      (mfderiv I₂ I₃ (fun w => (d.point w).val) u v)).1 = v := by
  have he : Flow.project d.box (fun w => (d.point w).val) =ᶠ[𝓝 u] id := by
    filter_upwards [d.open_domain.mem_nhds hu] with w hw
    exact d.chart.right_inv hw
  have hx : (d.point u).val ∈ d.box.source := d.inside (d.chart.map_target hu)
  rw [← d.adapted.projection hx ((d.point_regular hu).mdifferentiableAt one_ne_zero) v,
    he.fderiv_eq,fderiv_id]
  rfl

/-- Derivative at fixed travel time.
Apply the chain rule to the local fixed time representation. -/
theorem Transverse.transition_deriv (hu : u ∈ d.domain) (hv : G.moveInt n (d.point u) ∈ e.chart.source)
    (v : ℝ × ℝ) :
    let p := (d.point u).val
    let t := G.time p n
    fderiv ℝ (d.transition e n) u v =
      (chartVector e.box (A.act t p) (mfderiv I₃ I₃ (A.act t) p
        (mfderiv I₂ I₃ (fun w => (d.point w).val) u v))).1 := by
  intro p t
  have hq : A.act t p ∈ e.box.source := e.inside hv
  have hc := ((d.point_regular hu).mdifferentiableAt one_ne_zero)
  have hf := (A.spatial t p).mdifferentiableAt (by decide)
  rw [(d.fixed e n hu hv).fderiv_eq]
  exact (e.adapted.projection hq (hf.comp u hc) v).trans
    (congrArg (fun w => (chartVector e.box (A.act t p) w).1) (mfderiv_comp_apply u hf hc v))

/-- Diagonal derivative.
Invariance of the strong lines preserves each coordinate axis. -/
theorem Transverse.diagonal (hu : u ∈ d.domain) (hv : G.moveInt n (d.point u) ∈ e.chart.source)
    (v : ℝ × ℝ) :
    (v.1 = 0 → (fderiv ℝ (d.transition e n) u v).1 = 0) ∧
    (v.2 = 0 → (fderiv ℝ (d.transition e n) u v).2 = 0) := by
  let p := (d.point u).val
  let t := G.time p n
  have hx : p ∈ d.box.source := d.inside (d.chart.map_target hu)
  have hy : A.act t p ∈ e.box.source := e.inside hv
  obtain ⟨w,hw,h₁,h₂⟩ := project_vector d.adapted hx
    (mfderiv I₂ I₃ (fun v => (d.point v).val) u v) t
  have he := h₁.trans (d.point_deriv hu v)
  have hq := (h₂ e.box e.adapted hy).trans (d.transition_deriv e n hu hv v).symm
  rw [← hq]
  constructor
  · intro h
    have hs := (d.adapted.stable (v := w) hx).mpr ⟨hw,by rw [he,h]⟩
    exact ((e.adapted.stable hy).mp ((A.invariant t p w).1.mp hs)).2
  intro h
  have hs := (d.adapted.unstable (v := w) hx).mpr ⟨hw,by rw [he,h]⟩
  exact ((e.adapted.unstable hy).mp ((A.invariant t p w).2.mp hs)).2

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
