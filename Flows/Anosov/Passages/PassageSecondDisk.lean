module

public import Flows.Anosov.Passages.PassageSecondTime

/-! # Inverse time near a horizontal disk -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Normal
open Charts
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b d : Chart M} {x : Coordinates} {η t h : ℝ} {u : ℝ × ℝ}

/-- Restriction to a disk.
Hold the initial vertical coordinate fixed in the joint time map. -/
theorem disk_second (hb : Smooth b) (hx : (u,h) ∈ b.target)
    (hp : A.act t (b.symm (u,h)) ∈ b.source) (he : 0 < η) (he' : η ≤ 1) :
    HolderSecond η (diskFlow A b h) (u,t) := by
  let P := fun z : Coordinates => ((z.1,h),z.2)
  have hP : ContDiffAt ℝ 3 P (u,t) :=
    (contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd
  exact (timed_second hb hb hx hp he he').comp (f := P)
    (HolderSecond.of_three hP he.le he') he.le he'

/-- Inverse coordinates.
Apply local inversion to the regular disk flow. -/
theorem disk_inverse {J : Coordinates → Coordinates} (hb : Smooth b)
    (hu : ((J x).1,h) ∈ b.target)
    (hp : A.act (J x).2 (b.symm ((J x).1,h)) ∈ b.source)
    (hJ : ContDiffAt ℝ 1 J x)
    (hL : J ∘ diskFlow A b h =ᶠ[𝓝 (J x)] id)
    (hR : diskFlow A b h ∘ J =ᶠ[𝓝 x] id) (he : 0 < η) (he' : η ≤ 1) :
    HolderSecond η J x :=
  (disk_second hb hu hp he he').inverse hJ he.le he' hL hR

/-- Regularity of flight time.
Compose the inverse time coordinate with the fixed-time map on the initial disk. -/
theorem flight_second {J : Coordinates → Coordinates} (hb : Smooth b) (hd : Smooth d)
    (hx : (u,h) ∈ b.target) (hp : A.act t (b.symm (u,h)) ∈ d.source)
    (hJ : HolderSecond η J (d (A.act t (b.symm (u,h))))) (he : 0 < η) (he' : η ≤ 1) :
    HolderSecond η (fun v => t - (J (d (A.act t (b.symm (v,h))))).2) u := by
  let P := fun v => d (A.act t (b.symm (v,h)))
  have hP : ContDiffAt ℝ 3 P u := (fixed_three hb hd hx hp).comp u
    (f := fun v => (v,h)) (contDiffAt_id.prodMk contDiffAt_const)
  have h₁ := hJ.comp (f := P) (HolderSecond.of_three hP he.le he') he.le he'
  have h₂ : ContDiffAt ℝ 3 (fun z : Coordinates => t-z.2) ((J ∘ P) u) :=
    contDiffAt_const.sub contDiffAt_snd
  exact (HolderSecond.of_three h₂ he.le he').comp (f := J ∘ P) h₁ he.le he'

end Flows.Anosov.Flow.Normal
