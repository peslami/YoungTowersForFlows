module

public import Flows.Anosov.Passages.PassageSecondChart

/-! # Joint regularity of time and initial point -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Normal
open Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b c d : Chart M} {p : M} {x : Coordinates} {η t : ℝ}

/-- Time map in two charts.
Treat the initial coordinate and elapsed time as independent variables. -/
def timed (A : Flow M) (b d : Chart M) (z : Coordinates × ℝ) :=
  d (A.act z.2 (b.symm z.1))

/-- Regularity at fixed time.
Use spatial regularity in smooth coordinates. -/
theorem fixed_three (hb : Smooth b) (hd : Smooth d) (hx : x ∈ b.target)
    (hp : A.act t (b.symm x) ∈ d.source) :
    ContDiffAt ℝ 3 (d ∘ A.act t ∘ b.symm) x :=
  ((hd.1.contMDiffAt (d.open_source.mem_nhds hp)).comp x
    ((A.spatial t _).comp x (hb.2.contMDiffAt (b.open_target.mem_nhds hx)))).contDiffAt

/-- Decomposition near a prescribed time.
Express the flight through a short segment in an auxiliary chart. -/
theorem timed_formula (A : Flow M) (hx : x ∈ b.target) (hc : b.symm x ∈ c.source) (t : ℝ) :
    timed A b d =ᶠ[𝓝 (x,t)] (d ∘ A.act t ∘ c.symm) ∘ Function.uncurry (trajectory A c) ∘
      (fun z : Coordinates × ℝ => (c (b.symm z.1),z.2-t)) := by
  have h : ContinuousAt (fun z : Coordinates × ℝ => A.act (z.2-t) (b.symm z.1)) (x,t) :=
    A.joint.continuousAt.comp (f := fun z : Coordinates × ℝ => (z.2-t,b.symm z.1))
      ((continuousAt_snd.sub continuousAt_const).prodMk
        ((b.symm.continuousAt hx).comp continuousAt_fst))
  have hm : A.act (t-t) (b.symm x) ∈ c.source := by rwa [sub_self,A.zero]
  filter_upwards [continuousAt_fst ((b.symm.continuousAt hx) (c.open_source.mem_nhds hc)),
    h.eventually (c.open_source.mem_nhds hm)] with z hz hw
  change b.symm z.1 ∈ c.source at hz
  change A.act (z.2-t) (b.symm z.1) ∈ c.source at hw
  change d (A.act z.2 (b.symm z.1)) =
    d (A.act t (c.symm (c (A.act (z.2-t) (c.symm (c (b.symm z.1)))))))
  rw [c.left_inv hz,c.left_inv hw,A.add,show t+(z.2-t) = z.2 by ring]

/-- Joint second derivative.
Compose the short-time estimate with the map at the prescribed fixed time. -/
theorem timed_second (hb : Smooth b) (hd : Smooth d) (hx : x ∈ b.target)
    (hp : A.act t (b.symm x) ∈ d.source) (he : 0 < η) (he' : η ≤ 1) :
    HolderSecond η (timed A b d) (x,t) := by
  let := A.smooth
  obtain ⟨c,hc,hs,h₄⟩ := fourth (b.symm x)
  let P := fun z : Coordinates × ℝ => (c (b.symm z.1),z.2-t)
  let F := Function.uncurry (trajectory A c)
  have hP : ContDiffAt ℝ 3 P (x,t) :=
    ((chart_three hb hs hx hc).comp (x,t) contDiffAt_fst).prodMk
      (contDiffAt_snd.sub contDiffAt_const)
  have hF : HolderSecond η F (P (x,t)) := by
    unfold P
    rw [sub_self]
    exact (trajectories A hs (c.map_source hc)).second
      (velocity_three A hs h₄ (c.map_source hc)) he he'
  have hJ : ContDiffAt ℝ 3 (d ∘ A.act t ∘ c.symm) ((F ∘ P) (x,t)) := by
    change ContDiffAt ℝ 3 _ (c (A.act (t-t) (c.symm (c (b.symm x)))))
    rw [sub_self,A.zero,c.left_inv hc]
    exact fixed_three hs hd (c.map_source hc) (by rwa [c.left_inv hc])
  exact ((HolderSecond.of_three hJ he.le he').comp (f := F ∘ P)
    (hF.comp (f := P) (HolderSecond.of_three hP he.le he') he.le he') he.le he').congr
    (timed_formula A hx hc t)

end Flows.Anosov.Flow.Normal
