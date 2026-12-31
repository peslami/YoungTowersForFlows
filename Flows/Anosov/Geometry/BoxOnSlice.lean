module

public import Flows.Anosov.Geometry.BoxProjection

/-! # Restriction of a label to a transverse slice -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Normal
open Flows.Anosov.Charts
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {p : M} {η : ℝ}
    {L K : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}
    {G : Coordinates → ℝ × ℝ}

/-- Derivative on the projected plane.
The flow component of a vector contributes zero to the first integral. -/
theorem Adapted.on_plane (hg : Adapted A b L G p)
    (hd : DifferentiableAt ℝ G (b p)) (hx : (coords b p (A.X p)).2 ≠ 0)
    (v : TangentSpace I₃ p) :
    fderiv ℝ (fun u : ℝ × ℝ => (G (u,(b p).2)).1) (b p).1 (plane A b p v) =
      (fderiv ℝ G (b p) (coords b p v)).1 := by
  have hs := (hasFDerivAt_id (𝕜 := ℝ) (b p).1).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) (b p).2 (b p).1)
  have h := hasFDerivAt_fst.comp (b p).1 (hd.hasFDerivAt.comp (b p).1 hs)
  have hv := congrArg (fderiv ℝ G (b p)) (decompose (v := v) hx)
  rw [map_add,map_smul,hg.1] at hv
  rw [hv]
  simpa using! DFunLike.congr_fun h.fderiv (plane A b p v)

/-- Restriction to a prescribed slice.
Read the label at fixed height and use transversality to the second line. -/
theorem Label.on_slice (hg : Label A b L K η p G)
    (hX : (coords b p (A.X p)).2 ≠ 0) (he : 0 < η) (he' : η ≤ 1) :
    DiskLabel A b L K η p (fun u => (G (u,(b p).2)).1) := by
  let r := fun u : ℝ × ℝ => (u,(b p).2)
  have hs : ContDiffAt ℝ 2 r (b p).1 := contDiffAt_id.prodMk contDiffAt_const
  have hx := b.map_source hg.source
  have hv : (velocity A b (b p)).2 ≠ 0 := by rw [velocity,b.left_inv hg.source]; exact hX
  refine ⟨hg.smooth,hg.source,hX,?_,by simp only [hg.origin,Prod.fst_zero],?_,?_⟩
  · have hf : HolderDerivative η (G ∘ r) (b p).1 :=
      hg.regular.comp (f := r) (HolderDerivative.of_two he.le he' hs) he.le
    exact (HolderDerivative.of_two he.le he' contDiffAt_fst).comp hf he.le
  · have hc : Tendsto (b.symm ∘ r) (𝓝 (b p).1) (𝓝 p) := by
      have ht : Tendsto b.symm (𝓝 (b p)) (𝓝 p) := by
        simpa only [b.left_inv hg.source] using (b.symm.continuousAt hx).tendsto
      exact ht.comp hs.continuousAt
    have hn := (velocity_regular A hg.smooth hx).continuousAt.snd.eventually_ne hv
    filter_upwards [hs.continuousAt.eventually hn,hs.continuousAt (b.open_target.mem_nhds hx),
      hc.eventually hg.first,hc.eventually ((b.continuousAt hg.source).eventually
        (hg.regular.1.eventually (by simp)))] with u hu hx ha hd
    refine ⟨hu,fun v hv => ?_⟩
    have hh := ha.on_plane (hd.differentiableAt one_ne_zero) hu v
    rw [ha.2 _ hv] at hh
    change fderiv ℝ (fun w : ℝ × ℝ => (G (w,(b (b.symm (r u))).2)).1)
      (b (b.symm (r u))).1 (plane A b (b.symm (r u)) v) = 0 at hh
    rw [b.right_inv hx] at hh
    exact hh
  obtain ⟨w,hw,hn⟩ := hg.second
  refine ⟨w,hw,?_⟩
  rw [hg.first.self_of_nhds.on_plane (hg.regular.1.differentiableAt one_ne_zero) hX w]
  exact hn

end Flows.Anosov.Flow.Normal
