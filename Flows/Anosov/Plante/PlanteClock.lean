module

public import Flows.Anosov.Plante.PlanteSufficient
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Time measured by local primitives -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Flow.Potential
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {p : M} {t s : ℝ} {u : ℝ × ℝ}


variable (F G : A.Potential)

/-- Local clock.
Read the last coordinate after adding the primitive. -/
def clock (p : M) := (F.chart p).2

/-- Continuity of the clock.
Restrict to the chart source. -/
theorem clock_continuous (hp : p ∈ F.chart.source) : ContinuousAt F.clock p :=
  (F.chart.continuousAt hp).snd

/-- Translation at fixed disk coordinates.
The primitive cancels from the difference of two heights. -/
theorem translate (hu : (u,t) ∈ F.chart.target) (hv : (u,s) ∈ F.chart.target) :
    A.act (s-t) (F.chart.symm (u,t)) = F.chart.symm (u,s) := by
  have h := Plante.translate F.adapted (F.valid hu) (F.valid hv)
  rwa [show s-F.H u-(t-F.H u) = s-t by ring] at h

/-- Unit speed.
The local clock advances by the elapsed time near every chart point. -/
theorem clock_shift (hp : p ∈ F.chart.source) :
    ∀ᶠ z : M × ℝ in 𝓝 (p,0), F.clock (A.act z.2 z.1) = F.clock z.1 + z.2 := by
  let g := fun z : M × ℝ => ((F.chart z.1).1,(F.chart z.1).2 + z.2)
  have hc : ContinuousAt (fun z : M × ℝ => F.chart z.1) (p,0) :=
    (F.chart.continuousAt hp).comp continuousAt_fst
  have hg : ContinuousAt g (p,0) := hc.fst.prodMk (hc.snd.add continuousAt_snd)
  have ht : g (p,0) ∈ F.chart.target := by simpa [g] using F.chart.map_source hp
  filter_upwards [continuousAt_fst (F.chart.open_source.mem_nhds hp),
    hg (F.chart.open_target.mem_nhds ht)] with z hx hy
  have he := F.translate (F.chart.map_source hx) hy
  change A.act ((F.chart z.1).2+z.2-(F.chart z.1).2) (F.chart.symm (F.chart z.1)) =
    F.chart.symm (g z) at he
  rw [add_sub_cancel_left,F.chart.left_inv hx] at he
  rw [he,clock,F.chart.right_inv hy]
  rfl

/-- Locally constant differences.
Compare the clocks first along a leaf and then along the flow. -/
theorem clock_difference (hp : p ∈ F.chart.source) (hq : p ∈ G.chart.source) :
    ∀ᶠ q in 𝓝 p, G.clock q - F.clock q = G.clock p - F.clock p := by
  let u := (F.chart p).1
  let t := (F.chart p).2
  have hu : u ∈ F.domain t := F.chart.map_source hp
  have he : F.leaf t u = p := F.chart.left_inv hp
  have hm := F.overlap G hu (he.symm ▸ hq)
  have hc : ContinuousAt F.chart p := F.chart.continuousAt hp
  have hv : Tendsto (fun q => (F.chart q).1) (𝓝 p) (𝓝 u) := hc.fst
  have hl : Tendsto (fun q => F.leaf t (F.chart q).1) (𝓝 p) (𝓝 p) := by
    have h := ((F.regular t).continuousOn.continuousAt ((F.open_domain t).mem_nhds hu)).tendsto
    rw [he] at h
    exact h.comp hv
  have ht : Tendsto (fun q => (F.chart q).2 - t) (𝓝 p) (𝓝 0) := by
    simpa only [t,sub_self] using hc.snd.tendsto.sub_const t
  filter_upwards [F.chart.open_source.mem_nhds hp,hv ((F.open_domain t).mem_nhds hu),
    hv.eventually hm,(hl.prodMk_nhds ht).eventually (G.clock_shift hq)] with q hx hy h₁ h₂
  have h := F.translate (u := (F.chart q).1) (t := t) hy (F.chart.map_source hx)
  change A.act ((F.chart q).2-t) (F.leaf t (F.chart q).1) = F.chart.symm (F.chart q) at h
  rw [F.chart.left_inv hx] at h
  change G.clock (A.act ((F.chart q).2-t) (F.leaf t (F.chart q).1)) =
    G.clock (F.leaf t (F.chart q).1) + ((F.chart q).2-t) at h₂
  change A.act ((F.chart q).2-t) (F.leaf t (F.chart q).1) = q at h
  change G.clock (F.leaf t (F.chart q).1) = G.clock (F.leaf t u) at h₁
  rw [h,h₁,he] at h₂
  rw [h₂]
  change _ - (F.chart q).2 = G.clock p - t
  ring


end Flows.Anosov.Flow.Potential
