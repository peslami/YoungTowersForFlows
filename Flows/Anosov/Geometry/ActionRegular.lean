module

public import Flows.Anosov.Geometry.Estimate

/-! # Joint regularity of the projective action -/

@[expose] public section
open Manifold Bundle Set Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Normal
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
local notation "Iˢ" => 𝓘(ℝ, Coordinates × ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {p : M} {b d : Chart M} {s t : ℝ} {z : Coordinates × ℝ}

/-- Coordinate expression.
Use the initial point in the source chart and a real slope as the two arguments. -/
def expression (A : Flow M) (b d : Chart M) (t : ℝ) (z : Coordinates × ℝ) :=
  action A b d t (b.symm z.1) z.2

/-- Fiber component.
Extract the tangent vector in the model space. -/
theorem vector_part :
    ContMDiff (Iᶜ).tangent Iᶜ 2 (fun y : TangentBundle Iᶜ Coordinates => (y.2 : Coordinates)) :=
  contMDiff_snd_tangentBundle_modelSpace Coordinates Iᶜ

/-- Input to the tangent map.
Lift the base point and slope as a vector with first component one. -/
theorem chart_input :
    ContMDiff Iˢ (Iᶜ).tangent 2 (fun z : Coordinates × ℝ =>
      (⟨z.1,((1,z.2),0)⟩ : TangentBundle Iᶜ Coordinates)) := by
  intro z
  have h₁ : ContMDiffAt Iˢ Iᶜ 2 Prod.fst z := contDiffAt_fst.contMDiffAt
  have h₂ : ContDiffAt ℝ 2 (fun y : Coordinates × ℝ => (((1:ℝ),y.2),(0:ℝ))) z :=
    (contDiffAt_const.prodMk contDiffAt_snd).prodMk contDiffAt_const
  apply contMDiffAt_totalSpace_iff.mpr
  refine ⟨h₁,?_⟩
  convert! h₂.contMDiffAt using 1
  funext y
  simp

/-- Transported vector in coordinates.
Compose the tangent maps of the inverse chart, the flow and the target chart. -/
theorem image_regular (A : Flow M) (hb : Smooth b) (hd : Smooth d)
    (hz : z.1 ∈ b.target) (hy : A.act t (b.symm z.1) ∈ d.source) :
    ContDiffAt ℝ 2 (fun y : Coordinates × ℝ =>
      (coords d (A.act t (b.symm y.1))
        (A.push t (b.symm y.1) (representative b (b.symm y.1) y.2)) : Coordinates)) z := by
  let := A.smooth
  let V := fun y : Coordinates × ℝ => (⟨y.1,((1,y.2),0)⟩ : TangentBundle Iᶜ Coordinates)
  have h₁ : ContMDiffAt (Iᶜ).tangent (I₃).tangent 2 (tangentMap Iᶜ I₃ b.symm) (V z) :=
    (hb.2.contMDiffAt (b.open_target.mem_nhds hz)).contMDiffAt_tangentMap (by decide)
  let W := tangentMap Iᶜ I₃ b.symm ∘ V
  have h₂ : ContMDiffAt (I₃).tangent (I₃).tangent 2 (tangentMap I₃ I₃ (A.act t)) (W z) :=
    (A.spatial t (b.symm z.1)).contMDiffAt_tangentMap (by decide)
  let U := tangentMap I₃ I₃ (A.act t) ∘ W
  have h₃ : ContMDiffAt (I₃).tangent (Iᶜ).tangent 2 (tangentMap I₃ Iᶜ d) (U z) :=
    (hd.1.contMDiffAt (d.open_source.mem_nhds hy)).contMDiffAt_tangentMap (by decide)
  have h₄ := ((vector_part _).comp z (h₃.comp z (h₂.comp z (h₁.comp z (chart_input z))))).contDiffAt
  refine h₄.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt (b.open_target.mem_nhds hz)] with y hy'
  unfold representative
  rw [b.right_inv hy']
  rfl

/-- Generator in coordinates.
Evaluate the generator at the image point before applying the target differential. -/
theorem generator_regular (A : Flow M) (hb : Smooth b) (hd : Smooth d)
    (hz : z.1 ∈ b.target) (hy : A.act t (b.symm z.1) ∈ d.source) :
    ContDiffAt ℝ 2 (fun y : Coordinates × ℝ =>
      (coords d (A.act t (b.symm y.1)) (A.X (A.act t (b.symm y.1))) : Coordinates)) z := by
  let := A.smooth
  let p := A.act t (b.symm z.1)
  have h₀ : ContMDiffAt Iˢ Iᶜ 2 Prod.fst z := contDiffAt_fst.contMDiffAt
  have h₁ := ((hb.2.contMDiffAt (b.open_target.mem_nhds hz)).of_le
    (show (2 : WithTop ℕ∞) ≤ 3 by decide)).comp z h₀
  have h₂ : ContMDiffAt Iˢ I₃ 2 (fun y : Coordinates × ℝ => A.act t (b.symm y.1)) z :=
    ((A.spatial t _).of_le (by decide)).comp z h₁
  have h₃ : ContMDiffAt I₃ (I₃).tangent 2
      (fun p => (⟨p,A.X p⟩ : TangentBundle I₃ M)) p := (A.generator p).of_le (by decide)
  have h₄ : ContMDiffAt (I₃).tangent (Iᶜ).tangent 2 (tangentMap I₃ Iᶜ d)
      (⟨p,A.X p⟩ : TangentBundle I₃ M) :=
    (hd.1.contMDiffAt (d.open_source.mem_nhds hy)).contMDiffAt_tangentMap (by decide)
  exact ((vector_part _).comp z (h₄.comp z (h₃.comp z h₂))).contDiffAt

/-- Regularity at a transverse image.
The two nonzero denominators allow both projections to be differentiated twice. -/
theorem expression_regular (hb : Smooth b) (hd : Smooth d)
    (hz : z.1 ∈ b.target) (hy : A.act t (b.symm z.1) ∈ d.source)
    (hX : (coords d (A.act t (b.symm z.1)) (A.X (A.act t (b.symm z.1)))).2 ≠ 0)
    (hV : (plane A d (A.act t (b.symm z.1))
      (A.push t (b.symm z.1) (representative b (b.symm z.1) z.2))).1 ≠ 0) :
    ContDiffAt ℝ 2 (expression A b d t) z := by
  have h₁ := image_regular A hb hd hz hy
  have h₂ := generator_regular A hb hd hz hy
  have h₃ := h₁.fst.sub ((h₁.snd.div h₂.snd hX).smul h₂.fst)
  exact h₃.snd.div h₃.fst hV


variable {u w : TangentSpace I₃ p} {r a c : ℝ}

/-- Regularity on the cone.
Use the two frame bounds to verify the required nonvanishing conditions. -/
theorem cone_regular (hb : Smooth b) (hd : Smooth d)
    (hp : p ∈ b.source) (hy : A.act t p ∈ d.source)
    (hX : (coords b p (A.X p)).2 ≠ 0)
    (hX' : (coords d (A.act t p) (A.X (A.act t p))).2 ≠ 0)
    (h : Close (plane A b p u) (plane A b p w))
    (h' : Close (plane A d (A.act t p) (A.axis t p u a))
      (plane A d (A.act t p) (A.axis t p w c)))
    (hr : |r| ≤ 1) (hr' : |c/a*r| ≤ 1) (ha : 0 < a) (hc : 0 < c) :
    ContDiffAt ℝ 2 (expression A b d t)
      (b p,ratio (plane A b p u) (plane A b p w) r) := by
  apply expression_regular hb hd (b.map_source hp)
  · simpa [b.left_inv hp] using hy
  · exact (b.left_inv hp).symm ▸ hX'
  · let q := ratio (plane A b p u) (plane A b p w) r
    have h₁ : (plane A d (A.act t p) (A.push t p (representative b p q))).1 ≠ 0 :=
      read_den ((hb.slope hp hX h hr).push t ha hc) hX' h' hr'
    exact Eq.mp (congrArg (fun y => (plane A d (A.act t y)
      (A.push t y (representative b y q))).1 ≠ 0) (b.left_inv hp).symm) h₁

end Flows.Anosov.Flow.Normal
