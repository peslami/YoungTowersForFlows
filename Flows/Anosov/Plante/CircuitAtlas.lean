module

public import Flows.Anosov.Plante.CircuitPotential
public import Flows.Anosov.Plante.JointFoliation

/-! # Compatibility of the leaves on chart overlaps -/

@[expose] public section
open Manifold Bundle Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

section
variable (F G : A.Potential) {u : ℝ × ℝ} {t : ℝ}

/-- Derivative of the second height.
On the first leaf the second translated height has zero derivative. -/
theorem Potential.constant_derivative (hu : u ∈ F.domain t) (hp : F.leaf t u ∈ G.chart.source) :
    HasFDerivAt (fun v => (G.chart (F.leaf t v)).2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) u := by
  rw [G.source] at hp
  let V := G.box ∘ F.leaf t
  have hf := ((F.regular t).mdifferentiableOn one_ne_zero).mdifferentiableAt
    ((F.open_domain t).mem_nhds hu)
  have hv : DifferentiableAt ℝ V u :=
    mdifferentiableAt_iff_differentiableAt.mp ((G.adapted.forward hp).comp u hf)
  have hh := (G.smooth.differentiableOn one_ne_zero).differentiableAt
    (G.opened.mem_nhds (G.covers _ (G.box.map_source hp)))
  have hd := hv.hasFDerivAt.snd.add (hh.hasFDerivAt.comp u hv.hasFDerivAt.fst)
  refine hd.congr_fderiv ?_
  refine ContinuousLinearMap.ext (fun v => ?_)
  let w := mfderiv I₂ I₃ (F.leaf t) u v
  have he : fderiv ℝ V u v = Adapted.chartVector G.box (F.leaf t u) w := by
    have hm := mfderiv_comp_apply u (G.adapted.forward hp) hf v
    rw [mfderiv_eq_fderiv] at hm
    exact hm
  have hw : w ∈ A.stable (F.leaf t u) ⊔ A.unstable (F.leaf t u) := by
    rw [← F.tangent hu]
    exact ⟨v,rfl⟩
  have hz := A.θ_zero hw
  rw [G.adapted.coordinates hp,← he,add_comm] at hz
  rw [G.derivative _ (G.covers _ (G.box.map_source hp))]
  exact hz

/-- Agreement on overlaps.
The second height is constant on a sufficiently small ball in the first leaf. -/
theorem Potential.overlap (hu : u ∈ F.domain t) (hp : F.leaf t u ∈ G.chart.source) :
    ∀ᶠ v in 𝓝 u, (G.chart (F.leaf t v)).2 = (G.chart (F.leaf t u)).2 := by
  have hn := (F.open_domain t).mem_nhds hu
  have hm := (F.regular t).continuousOn.continuousAt hn
  have hs := inter_mem hn (hm (G.chart.open_source.mem_nhds hp))
  let g := fun v => (G.chart (F.leaf t v)).2
  let W := F.domain t ∩ F.leaf t ⁻¹' G.chart.source
  obtain ⟨r,hr,hw⟩ := Metric.mem_nhds_iff.mp (show W ∈ 𝓝 u from hs)
  have h (v : ℝ × ℝ) (hv : v ∈ Metric.ball u r) : HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] ℝ) v :=
    F.constant_derivative G (hw hv).1 (hw hv).2
  filter_upwards [Metric.ball_mem_nhds u hr] with v hv
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball u r).isPreconnected
    (fun w hw => (h w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (h w hw).fderiv) hv (Metric.mem_ball_self hr)

end

/-- Joint integrability from vanishing circulation.
Assemble the translated charts into a foliation atlas. -/
theorem joint_of_no_circuit (ha : A.HasBoxes) (hn : ¬A.SmallCircuit) :
    A.JointlyIntegrable := by
  have h (p : M) : ∃ F : A.Potential, p ∈ F.chart.source := by
    obtain ⟨b,hb,hp⟩ := ha p
    obtain ⟨F,hF⟩ := hb.potential hn
    exact ⟨F,by rwa [F.source,hF]⟩
  choose F hF using h
  refine ⟨fun p => (F p).chart,hF,?_,?_⟩
  · intro p t
    exact ⟨(F p).regular t,fun _ h => (F p).tangent h⟩
  · intro p q u t hu hp
    exact (F p).overlap (F q) (t := t) (u := u) hu hp

end Flows.Anosov.Flow
