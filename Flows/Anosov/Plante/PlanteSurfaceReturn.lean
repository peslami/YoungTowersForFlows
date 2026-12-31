module

public import Flows.Anosov.Plante.PlanteSlice

/-! # Regularity of section returns in local coordinates -/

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

/-- Preservation of horizontal coordinates.
Short motion along the flow changes only the height. -/
theorem horizontal (hb : A.Adapted b) (hp : p ∈ b.source) :
    ∀ᶠ z : M × ℝ in 𝓝 (p,0), (b (A.act z.2 z.1)).1 = (b z.1).1 := by
  let g := fun z : M × ℝ => ((b z.1).1,(b z.1).2 + z.2)
  have hc : ContinuousAt (fun z : M × ℝ => b z.1) (p,0) :=
    (b.continuousAt hp).comp continuousAt_fst
  have hg : ContinuousAt g (p,0) := hc.fst.prodMk (hc.snd.add continuousAt_snd)
  have ht : g (p,0) ∈ b.target := by simpa [g] using b.map_source hp
  filter_upwards [continuousAt_fst (b.open_source.mem_nhds hp),
    hg (b.open_target.mem_nhds ht)] with z hx hy
  have he := Plante.translate hb (b.map_source hx) hy
  change A.act ((b z.1).2+z.2-(b z.1).2) (b.symm (b z.1)) = b.symm (g z) at he
  rw [add_sub_cancel_left,b.left_inv hx] at he
  rw [he,b.right_inv hy]

section
open Transverse
variable (d e : G.Transverse) (n : ℤ) {u : ℝ × ℝ}

/-- Section transition.
Express the given integer iterate between two transverse charts. -/
def Transverse.transition (u : ℝ × ℝ) := e.chart (G.moveInt n (d.point u))

/-- Fixed time representation.
Replace the varying time locally by its value at the reference point. -/
theorem Transverse.fixed (hu : u ∈ d.domain) (hv : G.moveInt n (d.point u) ∈ e.chart.source) :
    d.transition e n =ᶠ[𝓝 u] fun v =>
      (e.box (A.act (G.time (d.point u).val n) (d.point v).val)).1 := by
  let t := G.time (d.point u).val n
  have hp : A.act t (d.point u).val ∈ e.box.source := e.inside hv
  have hc := (d.point_regular hu).continuousAt
  have hd : Tendsto (fun v => G.time (d.point v).val n - t) (𝓝 u) (𝓝 0) := by
    simpa only [t,Function.comp_apply,sub_self] using
      ((G.time_continuous_fixed n).continuousAt.comp hc).tendsto.sub_const t
  have he : ContinuousAt (fun v => A.act t (d.point v).val) u :=
    (A.spatial t).continuous.continuousAt.comp hc
  filter_upwards [(he.tendsto.prodMk_nhds hd).eventually (horizontal e.adapted hp)] with v hv
  change (e.box (A.act (G.time (d.point v).val n - t) (A.act t (d.point v).val))).1 = _ at hv
  rwa [A.add,sub_add_cancel] at hv

/-- Differentiability of the transition.
Use the spatial regularity of the fixed time map. -/
theorem Transverse.regular (hu : u ∈ d.domain) (hv : G.moveInt n (d.point u) ∈ e.chart.source) :
    ContDiffAt ℝ 1 (d.transition e n) u := by
  let t := G.time (d.point u).val n
  have hp : A.act t (d.point u).val ∈ e.box.source := e.inside hv
  have hc := e.adapted.2.1.contMDiffAt (e.box.open_source.mem_nhds hp)
  have hf : ContMDiffAt I₃ I₃ 1 (A.act t) (d.point u).val :=
    (A.spatial t _).of_le (by decide)
  exact (hc.comp u (hf.comp u (d.point_regular hu))).contDiffAt.fst.congr_of_eventuallyEq
    (d.fixed e n hu hv)

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
