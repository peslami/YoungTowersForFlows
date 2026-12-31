module

public import Flows.Anosov.Passages.PassageDiskAtlas
public import Flows.Anosov.Passages.PassageFrame

/-! # Projected coordinate vectors on a smooth disk -/

@[expose] public section
open Set Filter Manifold
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal Flow.Adapted Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b d : Chart M} {p : M} {η h : ℝ} {z : ℝ × ℝ}

/-- Coordinate surface.
Use the horizontal projection of the original chart on the adapted disk. -/
def surface (b d : Chart M) (z : ℝ × ℝ) := (b (d.symm (z,0))).1

/-- Transfer of tangent coordinates.
Apply the derivative of the change of coordinates. -/
theorem transfer_vector (hb : Smooth b) (hd : A.Adapted d)
    (hp : p ∈ b.source) (hq : p ∈ d.source) (v : TangentSpace I₃ p) :
    fderiv ℝ (b ∘ d.symm) (d p) (chartVector d p v) = coords b p v := by
  have hu := hd.back (d.map_source hq)
  have hv := (hb.1.contMDiffAt (b.open_source.mem_nhds
    (show d.symm (d p) ∈ b.source by rwa [d.left_inv hq]))).mdifferentiableAt (by decide)
  have he := mfderiv_comp_apply (d p) hv hu (chartVector d p v)
  rw [mfderiv_eq_fderiv] at he
  refine he.trans ?_
  unfold chartVector coords
  rw [hd.left hq,d.left_inv hq]

omit [ChartedSpace Space M] in
/-- Derivative on the disk.
Insert a zero time increment into the full derivative. -/
theorem surface_derivative (hf : DifferentiableAt ℝ (b ∘ d.symm) (z,0))
    (hs : ∀ᶠ w in 𝓝 z, (b (d.symm (w,0))).2 = h) (v : ℝ × ℝ) :
    fderiv ℝ (b ∘ d.symm) (z,0) (v,0) = (fderiv ℝ (surface b d) z v,0) := by
  have ht := hf.hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (0:ℝ))
  have hx := hasFDerivAt_fst.comp z ht
  have hy := hasFDerivAt_snd.comp z ht
  have he : Prod.snd ∘ ((b ∘ d.symm) ∘ fun w => (w,0)) =ᶠ[𝓝 z] fun _ => h := hs
  refine Prod.ext ?_ ?_
  · exact (DFunLike.congr_fun hx.fderiv v).symm
  exact DFunLike.congr_fun (hy.unique ((hasFDerivAt_const h z).congr_of_eventuallyEq he)) v

/-- Projection of the strong plane.
Read the horizontal derivative after removing the generator component. -/
theorem surface_plane (hb : Smooth b) (hd : A.Adapted d)
    (hp : p ∈ b.source) (hq : p ∈ d.source) (hz : d p = (z,0))
    (hX : (coords b p (A.X p)).2 ≠ 0)
    (hf : DifferentiableAt ℝ (b ∘ d.symm) (z,0))
    (hs : ∀ᶠ w in 𝓝 z, (b (d.symm (w,0))).2 = h) (v : TangentSpace I₃ p) :
    plane A b p v = fderiv ℝ (surface b d) z (chartVector d p v).1 := by
  let w := chartVector d p v
  have ht := transfer_vector hb hd hp hq v
  have hu := transfer_vector hb hd hp hq (A.X p)
  rw [generator hd hq,hz] at hu
  rw [hz] at ht
  have he : (show Coordinates from coords b p v) = ((fderiv ℝ (surface b d) z w.1,0) : Coordinates) +
      w.2 • (show Coordinates from coords b p (A.X p)) := by
    rw [← ht,← hu,← surface_derivative hf hs,← map_smul,← map_add]
    simp [w,Prod.smul_mk,Prod.mk_add_mk]
  have hf := congrArg Prod.fst he
  have hg := congrArg Prod.snd he
  rw [plane_apply]
  erw [hf,hg]
  let X : Coordinates := coords b p (A.X p)
  change fderiv ℝ (surface b d) z w.1 + w.2 • X.1 -
    ((0 + w.2 * X.2) / X.2) • X.1 = fderiv ℝ (surface b d) z w.1
  rw [zero_add,mul_div_cancel_right₀ _ (show X.2 ≠ 0 from hX),add_sub_cancel_right]

end Flows.Anosov.Passage
