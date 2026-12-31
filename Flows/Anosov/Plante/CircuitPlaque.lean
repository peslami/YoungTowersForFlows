module

public import Flows.Anosov.Plante.CircuitGraph

/-! # Local primitives supplied by the joint foliation -/

@[expose] public section
open Manifold Bundle Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M}

/-- Primitive supplied by a leaf.
Parametrize a plaque as a graph over a neighborhood on the disk. -/
theorem Adapted.primitive_of_leaf (hb : A.Adapted b)
    {f : ℝ × ℝ → M} {u : ℝ × ℝ} {S : Set (ℝ × ℝ)} (hs : IsOpen S) (hu : u ∈ S)
    (hp : f u ∈ b.source) (hc : ContMDiffOn I₂ I₃ 1 f S)
    (hr : ∀ a ∈ S, (mfderiv I₂ I₃ f a).range = A.stable (f a) ⊔ A.unstable (f a)) :
    ∃ H : ℝ × ℝ → ℝ, ∀ᶠ z in 𝓝 (project b f u), HasFDerivAt H ((A.coefficients b).linear z) z := by
  have hn := hs.mem_nhds hu
  have hd := hc.contMDiffAt hn
  have ht : ContDiffAt ℝ 1 (project b f) u :=
    ((hb.2.1.contMDiffAt (b.open_source.mem_nhds hp)).comp u hd).contDiffAt.fst
  obtain ⟨g,hgu,hgc,hg⟩ := inverse ht (hb.projected_onto hp (hd.mdifferentiableAt one_ne_zero) (hr u hu))
  refine ⟨fun z => -(b (f (g z))).2,?_⟩
  have hg' : Tendsto g (𝓝 (project b f u)) (𝓝 u) := by simpa only [hgu] using hgc.tendsto
  have hm : ∀ᶠ a in 𝓝 u, a ∈ S ∧ f a ∈ b.source :=
    inter_mem hn (hd.continuousAt (b.open_source.mem_nhds hp))
  have hi : project b f ∘ g =ᶠ[𝓝 (project b f u)] id := hg.mono fun _ h => h.2
  filter_upwards [hg'.eventually hm,hg,eventually_eventually_nhds.mpr hi] with z hz h₁ h₂
  exact hb.graph_deriv hz.2
    ((hc.contMDiffAt (hs.mem_nhds hz.1)).mdifferentiableAt one_ne_zero) (hr _ hz.1) h₁.1 rfl h₂

/-- Primitive at each disk point.
Use the joint leaf passing through the chosen point. -/
theorem Adapted.primitive_of_joint (hb : A.Adapted b) (h : A.JointlyIntegrable)
    {z : ℝ × ℝ} (hz : (z,(0:ℝ)) ∈ b.target) :
    ∃ H : ℝ × ℝ → ℝ, ∀ᶠ w in 𝓝 z, HasFDerivAt H ((A.coefficients b).linear w) w := by
  obtain ⟨B,hB,hc,_⟩ := h
  let p := disk b z
  let u := (B p p).1
  let t := (B p p).2
  let f := fun a => (B p).symm (a,t)
  let S := {a | (a,t) ∈ (B p).target}
  have ho : IsOpen S := (B p).open_target.preimage (continuous_id.prodMk continuous_const)
  have hu : u ∈ S := (B p).map_source (hB p)
  have he : f u = p := (B p).left_inv (hB p)
  have hp : f u ∈ b.source := by rw [he]; exact b.map_target hz
  have hh := hb.primitive_of_leaf ho hu hp (hc p t).1 (hc p t).2
  have hq : project b f u = z := by
    rw [project,he]
    exact congrArg Prod.fst (b.right_inv hz)
  rwa [hq] at hh

end Flows.Anosov.Flow
