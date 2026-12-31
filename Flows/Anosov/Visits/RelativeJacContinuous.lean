module

public import Flows.Anosov.Visits.PassageCocycle

/-! # Continuity of the fixed-time Jacobian -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {b : Chart M} {z : Coordinates}

/-- Chartwise continuity.
Evaluate the continuous reference volume on a moving frame. -/
theorem jac_chart (h : Reference A V) (T : ℝ) (hb : A.Adapted b) (hz : z ∈ b.target) :
    ContinuousAt (h.jac T ∘ b.symm) z := by
  let := A.smooth
  let g := A.act T ∘ b.symm
  let w := fun i x => mfderiv I₃ I₃ (A.act T) (b.symm x) (frame b x i)
  have hg : ContinuousAt g z := (A.spatial T).continuous.continuousAt.comp
    (b.symm.continuousAt hz)
  have hw (i) : ContinuousAt (fun x => (⟨g x,w i x⟩ : TangentBundle I₃ M)) z := by
    let e : Coordinates := ![(0,1),((1,0),0),((0,1),0)] i
    let f : Coordinates × Coordinates → TangentBundle Iᶜ Coordinates :=
      (tangentBundleModelSpaceHomeomorph Iᶜ).symm
    have hf : Continuous f := (tangentBundleModelSpaceHomeomorph Iᶜ).symm.continuous
    have ht : ContinuousAt (tangentMap Iᶜ I₃ b.symm) (f (z,e)) :=
      (hb.2.2.1.contMDiffAt (b.open_target.mem_nhds hz)).continuousAt_tangentMap (by decide)
    have h₀ := (ht.comp hf.continuousAt).comp (f := fun z : Coordinates => (z,e))
      (continuous_id.prodMk (continuous_const (y := e))).continuousAt
    exact ((A.spatial T (b.symm z)).continuousAt_tangentMap (by decide)
      (x₀ := ⟨b.symm z,frame b z i⟩)).comp
        (f := fun x => (⟨b.symm x,frame b x i⟩ : TangentBundle I₃ M)) (x := z) h₀
  obtain ⟨hp,hc⟩ := h.chart hb hz
  refine (((h.continuous g w z hg hw).abs.div hc hp.ne').congr ?_)
  filter_upwards [b.open_target.mem_nhds hz] with x hx
  exact (div_eq_iff (h.chart hb hx).1.ne').mpr (h.jac_spec T (b.symm x) (frame b x))

/-- Continuity on the manifold.
Use an adapted box around each initial point. -/
theorem jac_continuous (h : Reference A V) (T : ℝ) : Continuous (h.jac T) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨U,hu,_⟩ := Box.around A p
  have hd := (jac_chart h T U.adapted (U.b.map_source hu.1)).comp (U.b.continuousAt hu.1)
  apply hd.congr
  filter_upwards [U.b.open_source.mem_nhds hu.1] with x hx
  exact congrArg (h.jac T) (U.b.left_inv hx)

end Flows.Anosov.Relative
