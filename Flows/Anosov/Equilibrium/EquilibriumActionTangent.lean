module

public import Flows.Anosov.Plante.CircuitCriterion
public import Flows.Anosov.Plante.CircuitCoordinates

/-! # Continuity of the tangent flow -/

@[expose] public section
open Manifold Bundle Set Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {x : M} {s : ℝ}

/-- Elapsed time in a chart.
Identify the translated point for small time. -/
theorem Adapted.elapsed (hb : A.Adapted b) (hx : x ∈ b.source)
    (hs : b x + (0,s) ∈ b.target) :
    A.act s x = b.symm (b x + (0,s)) := by
  have he := hb.2.2.2.1 (b x).1 (b x).2 (b.map_source hx)
  have ha : b x + (0,s) = ((b x).1,(b x).2+s) := Prod.ext (add_zero _) rfl
  have ht := hb.2.2.2.1 (b x).1 ((b x).2+s) (ha ▸ hs)
  change b.symm (b x) = _ at he
  rw [b.left_inv hx] at he
  calc
    _ = A.act s (A.act (b x).2 (b.symm ((b x).1,0))) := congrArg (A.act s) he
    _ = _ := by rw [A.add,add_comm]; rw [ha]; exact ht.symm

/-- Tangent in a chart.
Differentiate the local translation. -/
theorem Adapted.elapsed_tangent (hb : A.Adapted b) (hx : x ∈ b.source)
    (hs : b x + (0,s) ∈ b.target) (v : TangentSpace I₃ x) :
    tangentMap I₃ I₃ (A.act s) (⟨x,v⟩ : TangentBundle I₃ M) =
    tangentMap Iᶜ I₃ b.symm
      (⟨b x + (0,s),chartVector b x v⟩ : TangentBundle Iᶜ Coordinates) := by
  let g := fun z : Coordinates => z + (0,s)
  have hg := (hasFDerivAt_id (𝕜 := ℝ) (b x)).add_const ((0,s) : Coordinates)
  have hd : MDifferentiableAt Iᶜ Iᶜ g (b x) :=
    mdifferentiableAt_iff_differentiableAt.mpr hg.differentiableAt
  have hc := hd.comp x (hb.forward hx)
  have he : A.act s =ᶠ[𝓝 x] b.symm ∘ (g ∘ b) := by
    filter_upwards [b.open_source.mem_nhds hx,hc.continuousAt
      (b.open_target.mem_nhds (show (g ∘ b) x ∈ b.target from hs))] with y hy hy'
    exact hb.elapsed hy hy'
  have hv : A.push s x v = mfderiv Iᶜ I₃ b.symm (b x + (0,s)) (chartVector b x v) := by
    rw [push,he.mfderiv_eq]
    change mfderiv I₃ I₃ (b.symm ∘ (g ∘ b)) x v = _
    rw [mfderiv_comp_apply x (hb.back hs) hc,
      mfderiv_comp_apply x hd (hb.forward hx),mfderiv_eq_fderiv]
    change HasFDerivAt g _ (b x) at hg
    rw [hg.fderiv]
    rfl
  exact congrArg₂ (fun y : M => fun w : Space => (⟨y,w⟩ : TangentBundle I₃ M))
    (hb.elapsed hx hs) hv

/-- Local tangent action.
Prove continuity near time zero. -/
theorem tangent_near (A : Flow M) (v : TangentBundle I₃ M) :
    letI := A.smooth
    ContinuousAt (fun p : ℝ × TangentBundle I₃ M => tangentMap I₃ I₃ (A.act p.1) p.2) (0,v) := by
  let := A.smooth
  obtain ⟨b,hb,hx⟩ := A.hasBoxes v.1
  let p : ℝ × TangentBundle I₃ M := (0,v)
  let F := fun z : ℝ × TangentBundle I₃ M => tangentMap I₃ Iᶜ b z.2
  have hF : ContinuousAt F p :=
    ((hb.2.1.contMDiffAt (b.open_source.mem_nhds hx)).continuousAt_tangentMap
      (by decide) (x₀ := v)).comp (f := Prod.snd) (x := p) continuousAt_snd
  have he := (tangentBundleModelSpaceHomeomorph Iᶜ).continuous.continuousAt.comp hF
  let G := fun z : ℝ × TangentBundle I₃ M =>
    (((F z).1 + (0,z.1), (F z).2) : Coordinates × Coordinates)
  have hG : ContinuousAt G p :=
    (he.fst.add (continuousAt_const.prodMk continuousAt_fst)).prodMk he.snd
  have hpt : (G p).1 ∈ b.target := by
    change b v.1 + (0,(0:ℝ)) ∈ b.target
    change b v.1 + 0 ∈ b.target
    rw [add_zero]; exact b.map_source hx
  let R := (tangentBundleModelSpaceHomeomorph Iᶜ).symm
  have hR := R.continuous.continuousAt.comp hG
  have hh := (hb.2.2.1.contMDiffAt (b.open_target.mem_nhds hpt)).continuousAt_tangentMap
    (by decide) (x₀ := R (G p))
  apply (hh.comp (f := R ∘ G) (x := p) hR).congr
  have hx' : ContinuousAt (fun z : ℝ × TangentBundle I₃ M => z.2.1) p :=
    (FiberBundle.continuous_proj Space (fun x : M => TangentSpace I₃ x)).continuousAt.comp
      (f := Prod.snd) (x := p) continuousAt_snd
  filter_upwards [hx' (b.open_source.mem_nhds hx),
    hG.fst (b.open_target.mem_nhds hpt)] with z hz hw
  exact (hb.elapsed_tangent hz hw z.2.2).symm

/-- Tangent action.
Translate the estimate to arbitrary time. -/
theorem tangent_action_continuous (A : Flow M) :
    letI := A.smooth
    Continuous (fun p : ℝ × TangentBundle I₃ M => tangentMap I₃ I₃ (A.act p.1) p.2) := by
  let := A.smooth
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,v⟩
  let F := fun p : ℝ × TangentBundle I₃ M =>
    (p.1-t,tangentMap I₃ I₃ (A.act t) p.2)
  have h : ContinuousAt F (t,v) := (continuousAt_fst.sub continuousAt_const).prodMk
    (((A.spatial t v.1).continuousAt_tangentMap (by decide) (x₀ := v)).comp (f := Prod.snd) (x := (t,v)) continuousAt_snd)
  have hh := A.tangent_near (tangentMap I₃ I₃ (A.act t) v)
  rw [← show F (t,v) = (0,tangentMap I₃ I₃ (A.act t) v) by simp [F]] at hh
  apply (hh.comp h).congr
  exact Eventually.of_forall fun p => by
    change tangentMap I₃ I₃ (A.act (p.1-t)) (tangentMap I₃ I₃ (A.act t) p.2) = _
    rw [← tangentMap_comp_at _ ((A.spatial (p.1-t)).mdifferentiable (by decide) _)
      ((A.spatial t).mdifferentiable (by decide) _)]
    rw [show A.act (p.1-t) ∘ A.act t = A.act p.1 by funext x; simp [A.add]]

/-- Tangent energy.
Square the length of the transported vector. -/
def tangentEnergy (A : Flow M) (x : M) (v : TangentSpace I₃ x) (t : ℝ) :=
  A.len (A.act t x) (A.push t x v) ^ 2

/-- Continuous energy.
Compose the tangent flow with the metric. -/
theorem energy_continuous (A : Flow M) :
    letI := A.smooth
    Continuous (fun p : ℝ × TangentBundle I₃ M => A.tangentEnergy p.2.1 p.2.2 p.1) := by
  let := A.smooth
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (A.len_continuous (b := fun z : ℝ × TangentBundle I₃ M => A.act z.1 z.2.1)
    (v := fun z => A.push z.1 z.2.1 z.2.2) (p := p)
      A.tangent_action_continuous.continuousAt).pow 2

/-- Energy after translation.
Use the composition law for derivatives. -/
theorem energy_add (A : Flow M) (x : M) (v : TangentSpace I₃ x) (s t : ℝ) :
    A.tangentEnergy (A.act s x) (A.push s x v) t = A.tangentEnergy x v (t+s) := by
  exact congrArg (fun r : ℝ => r^2)
    (congrArg₂ (fun y : M => fun w : Space => A.len y w) (A.add t s x)
      (A.push_comp t s x v))

end Flows.Anosov.Flow
end
