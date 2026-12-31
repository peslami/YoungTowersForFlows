import Flows.Billiards3D.Transport.WeakPosition
import Flows.Billiards3D.Transport.EndLocalLipRay
import Flows.Billiards3D.Transport.TransportBlock
import Flows.Billiards3D.Rotation.RotationOrbitAtlasContraction

/-! # Earlier charts on the interior of a retained history -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk

variable {D : Disk} {U : Bounds} {l : ℝ} {k i : ℕ} {m : StdPair}
    {ψ : E2 → E2} {x y : E2}
open Guard

/-- Null sets in a chart.
The inverse coordinates are differentiable on the open image.
This allows the exceptional set in the plane to depend on the index. -/
theorem Leaf.pull_ae {K M C : ℝ} (g : D.Leaf l k K M C m ψ)
    {Q : E2 → Prop} (hq : ∀ᵐ u ∂volume.restrict (ball D.z D.δ), Q u) :
    ∀ᵐ x ∂volume, x ∈ m.D → Q (ψ x) := by
  let S := {u | u ∈ ψ '' m.D ∧ ¬ Q u}
  let f := Function.invFunOn ψ m.D
  have hn : volume S = 0 := by
    apply measure_mono_null _ (ae_iff.mp ((ae_restrict_iff' measurableSet_ball).mp hq))
    rintro u ⟨⟨x,hx,rfl⟩,hu⟩ h
    exact hu (h (g.mem x hx))
  have hf : DifferentiableOn ℝ f S := by
    rintro u ⟨⟨x,hx,rfl⟩,_⟩
    obtain ⟨a,ha,he⟩ := g.change.inverse hx
    apply DifferentiableAt.differentiableWithinAt
    refine (ha.differentiableAt one_ne_zero).congr_of_eventuallyEq ?_
    filter_upwards [he] with u hu
    exact (congrArg f hu.2.symm).trans (g.change.injective.leftInvOn_invFunOn hu.1)
  have he := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf hn
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp he] with x hx
  intro hm
  by_contra hh
  exact hx ⟨ψ x,⟨mem_image_of_mem ψ hm,hh⟩,g.change.injective.leftInvOn_invFunOn hm⟩

/-- All earlier charts through a fixed point.
For each fixed tilt we remove one null set of terminal coordinates. -/
theorem Ready.predecessors (h : D.Ready U) (hl : l ∈ Ioo (0:ℝ) 1)
    (g : D.Leaf l k U.K U.M U.C m ψ) :
    ∀ᵐ x ∂volume, x ∈ m.D → ∀ i : ℕ, 1 ≤ i →
      ∃ m' φ, D.Leaf l i U.K U.M U.C m' φ ∧ ψ x ∈ φ '' m'.D := by
  apply g.pull_ae (Q := fun u => ∀ i : ℕ, 1 ≤ i → ∃ m₁ φ, D.Leaf l i U.K U.M U.C m₁ φ ∧ u ∈ φ '' m₁.D)
  refine ae_all_iff.mpr (fun i => ?_)
  by_cases hi : 1 ≤ i
  · filter_upwards [h.charts l hl i hi (fun _ _ _ => True) (fun _ _ _ => by simp)]
      with u hu
    obtain ⟨m',φ,hφ,v,hv,rfl,_⟩ := hu
    exact fun _ => ⟨m',φ,hφ,mem_image_of_mem φ hv⟩
  exact Eventually.of_forall (fun _ h' => False.elim (hi h'))

/-- Retention and the obstacle list on one neighborhood. -/
theorem Ready.nearby (h : D.Ready U) (hl : l ∈ Ioo (0:ℝ) 1)
    (hf : ContinuousAt ψ x) (hc : (ψ x,l) ∈ D.live (k+1)) :
    ∃ j : Fin (k+1) → Fin D.T.k, ∃ z : Fin (k+1) → Fin 3 → ℤ,
      ∀ᶠ y in 𝓝 x, (ψ y,l) ∈ D.live (k+1) ∧ ∀ i : Fin (k+1),
        D.T.IsCol (D.pos i (ψ y,l)) (j i) (z i) (D.T.tau1 (D.pos i (ψ y,l))) := by
  have hψ : ContinuousAt (fun y => (ψ y,l)) x := hf.prodMk_nhds continuousAt_const
  have he (i : Fin (k+1)) : ∃ j z, ∀ᶠ y in 𝓝 x,
      D.cut i (ψ y,l) ≠ 0 ∧ D.T.IsCol (D.pos i (ψ y,l)) j z (D.T.tau1 (D.pos i (ψ y,l))) := by
    have hi : (ψ x,l) ∈ D.live (i.val+1) := History.retained_mono i.isLt hc
    obtain ⟨j,z,hz⟩ := h.obstacle hi.1 hl (subset_closure hi)
    have hw : width D.δ D.e D.θ i ∈ Ioc (0:ℝ) (1/2) :=
      ⟨width_pos h.radius.1 h.aperture.1 h.decay.1 i,
        (width_le h.radius.1 h.aperture.1 h.decay i).1.trans (le_min_iff.mp h.small).1⟩
    have hd := global_smooth h.adm (h.omega (p := (ψ x,l)) hi.1 hl i).1.2.1 hw
    have hh : ContinuousAt (fun y => D.cut i (ψ y,l)) x :=
      hd.continuousAt.comp (f := fun y => D.pos i (ψ y,l))
        ((h.slice_deriv hl hc (Nat.le_of_lt_succ i.isLt)).fst.continuousAt.comp hf)
    exact ⟨j,z,(hh.eventually_ne (hc.2.2 i i.isLt)).and (hψ.eventually hz)⟩
  choose j z hz using he
  refine ⟨j,z,?_⟩
  filter_upwards [eventually_all.mpr hz,hf.eventually (isOpen_ball.mem_nhds hc.1)] with y hy hu
  exact ⟨⟨hu,hc.2.1,fun i hi => (hy ⟨i,hi⟩).1⟩,fun i => (hy i).2⟩

end Flows.Billiards3D.Front.Rotation.Transport.Disk
