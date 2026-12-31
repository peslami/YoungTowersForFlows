module

public import Flows.Anosov.Visits.PassageReference

/-! # Coordinate coefficients of a smooth reference volume -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Passage.SmoothVolume
open Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {b : Chart M}

/-- Preferred coefficient.
Evaluate the volume on the transported model basis. -/
def coefficient (V : Volume M) (p : M) (z : Space) :=
  let c := chartAt Space p
  V (c.symm z) (fun i => mfderiv I₃ I₃ c.symm z (e i))

/-- Evaluation on tangent frames.
Use the determinant of the coordinates of the frame. -/
theorem coefficient_eval [IsManifold I₃ ∞ M] (V : Volume M) (p y : M)
    (hy : y ∈ (chartAt Space p).source) (v : Fin 3 → TangentSpace I₃ y) :
    V y v = coefficient V p (chartAt Space p y) * localForm p y v := by
  let c := chartAt Space p
  let L := (mfderiv I₃ I₃ c.symm (c y)).toLinearMap
  let w := (mfderiv I₃ I₃ c y).toLinearMap ∘ v
  let G := (V y).compLinearMap L
  have hc : ContMDiffOn I₃ I₃ 1 c c.source := contMDiffOn_chart
  have hb : ContMDiffOn I₃ I₃ 1 c.symm c.target := contMDiffOn_chart_symm
  have h₁ := (hc.contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt one_ne_zero
  have h₂ := (hb.contMDiffAt (c.open_target.mem_nhds (c.map_source hy))).mdifferentiableAt one_ne_zero
  have hw : L ∘ w = v := by
    funext i
    refine (mfderiv_comp_apply y h₂ h₁ (v i)).symm.trans ?_
    have he : c.symm ∘ c =ᶠ[𝓝 y] id :=
      eventuallyEq_of_mem (c.open_source.mem_nhds hy) (fun _ hz => c.left_inv hz)
    rw [he.mfderiv_eq,mfderiv_id]
    rfl
  have h : coefficient V p (c y) = G e := by
    change V (c.symm (c y)) (fun i => L (e i)) = _
    rw [c.left_inv hy]
    rfl
  have hd : G w = G e * e.det w :=
    congrArg (fun D : Space [⋀^Fin 3]→ₗ[ℝ] ℝ => D w) (G.eq_smul_basis_det e)
  change V y v = coefficient V p (c y) * e.det w
  rw [h,← hd]
  exact congrArg (V y) hw.symm

/-- Regularity in smooth charts.
Read the unsigned density in any chart with three derivatives. -/
theorem Smooth.density (hs : Smooth V) (h : Reference A V) (hb : Normal.Smooth b) :
    ContDiffOn ℝ 2 (chartDensity V b) b.target := by
  let := A.smooth
  intro x hx
  let p := b.symm x
  let c := chartAt Space p
  have hp : b.symm x ∈ c.source := mem_chart_source _ _
  have h₁ := hb.2.contMDiffAt (b.open_target.mem_nhds hx)
  have hc : ContMDiffOn I₃ I₃ 3 c c.source := contMDiffOn_chart
  have h₂ := hc.contMDiffAt (c.open_source.mem_nhds hp)
  have hF : ContDiffAt ℝ 3 (c ∘ b.symm) x := contMDiffAt_iff_contDiffAt.mp (h₂.comp x h₁)
  have hG : ContDiffOn ℝ ∞ (coefficient V p) c.target := hs p
  let f := fun z => V (b.symm z) (frame b z)
  have hf : ContDiffAt ℝ 2 f x := by
    have hd := ((hG.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
      (c.open_target.mem_nhds (c.map_source hp))).comp x (hF.of_le (by decide))
    apply (hd.mul (local_density p hb hx hp)).congr_of_eventuallyEq
    filter_upwards [h₁.continuousAt (c.open_source.mem_nhds hp)] with z hz
    exact coefficient_eval V p _ hz _
  have hn : f x ≠ 0 := abs_pos.mp (Visits.smooth_density_pos h hb hx)
  change ContDiffWithinAt ℝ 2 (fun z => |f z|) b.target x
  apply ContDiffAt.contDiffWithinAt
  rcases hn.lt_or_gt with hl|hl
  · apply hf.neg.congr_of_eventuallyEq
    filter_upwards [hf.continuousAt.eventually (gt_mem_nhds hl)] with z hz
    exact abs_of_neg hz
  apply hf.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hl)] with z hz
  exact abs_of_pos hz

end Flows.Anosov.Passage.SmoothVolume
