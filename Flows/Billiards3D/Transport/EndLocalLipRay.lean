import Flows.Billiards3D.Transport.TransportRay
import Flows.Billiards3D.Transport.EndLocalLip

/-! # Operator extensions at a retained collision -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard Angular Smoothing
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {D : Disk} {k : ℕ} {p : Label} {s ε : ℝ} {H G : J → ℝ}
open History
variable {U : Bounds}

/-- The collision label is fixed on a neighborhood. -/
theorem Ready.obstacle (h : D.Ready U) (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (hc : p ∈ closure (D.live (k+1))) :
    ∃ i z, ∀ᶠ q in 𝓝 p, D.T.IsCol (D.pos k q) i z (D.T.tau1 (D.pos k q)) := by
  have hh := h.smooth hu hl (closure_mono
    (show D.live (k+1) ⊆ D.live k from retained_mono (Nat.le_succ k)) hc)
  obtain ⟨_,hε,hgeo⟩ := h.margin
  obtain ⟨i,z,hi,hcl⟩ := (section_hit h.adm h.radius.1 h.aperture.1 h.decay h.small hε hgeo
    hc hh.1.continuousAt).2
  have hp : ContinuousAt (D.pos k) p := hh.1.continuousAt.fst
  refine ⟨i,z,?_⟩
  filter_upwards [hp.eventually (eventually_first_col hi hcl)] with q hq
  exact hq.2.symm ▸ hq.1

/-- The state and curvature have local Lipschitz bounds. -/
theorem Ready.maps (h : D.Ready U) (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (hc : p ∈ closure (D.live k)) :
    LocalLip (D.pos k) p ∧ LocalLip (fun q => recover (D.A k q)) p ∧ LocalLip (D.K k) p := by
  have hh := h.smooth hu hl hc
  obtain ⟨_,_,hr,hk⟩ := Smooth.frames hh (h.rank hu hl hc)
  exact ⟨of_c1 hh.1.fst,hr,hk⟩

/-- Local parametrization by the collision data. -/
theorem Ready.data (h : D.Ready U) (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (hc : p ∈ closure (D.live (k+1)))
    (i : Fin D.T.k) (z : Fin 3 → ℤ)
    (hi : D.T.IsCol (D.pos k p) i z (D.T.tau1 (D.pos k p))) :
    let f := fun q => fromState U.Q (D.T.ctr i z) (D.T.radius i) (D.pos k q,D.K k q)
    f p = Angular.ray U.Q (hit hi) (D.K k p) ∧ LocalLip f p := by
  intro f
  obtain ⟨hp,_,hk⟩ := h.maps hu hl (closure_mono
    (show D.live (k+1) ⊆ D.live k from retained_mono (Nat.le_succ k)) hc)
  have hr := D.T.radius_pos i
  obtain ⟨hd,hv⟩ := (hit hi).colDisc_pos hr hi.inner_normal_neg
  constructor
  · unfold f fromState Angular.ray Hit.normal Hit.point colNormal colPoint
    rw [(hit hi).τ_eq_colTime hr hv]
  have ht := contDiffAt_colTime hd hv
  have hn : ContDiffAt ℝ 1 (colNormal (D.T.ctr i z) (D.T.radius i)) (D.pos k p) :=
    (contDiffAt_const (c := (D.T.radius i)⁻¹)).smul
      ((contDiffAt_fst.add (ht.smul contDiffAt_snd)).sub (contDiffAt_const (c := D.T.ctr i z)))
  have hh : ContDiffAt ℝ 1 (fromState U.Q (D.T.ctr i z) (D.T.radius i)) (D.pos k p,D.K k p) :=
    ((hn.comp (D.pos k p,D.K k p) contDiffAt_fst).prodMk
      (contDiffAt_fst.snd.prodMk ((ht.comp (D.pos k p,D.K k p) contDiffAt_fst).prodMk contDiffAt_const))).prodMk
        contDiffAt_snd
  exact LocalLip.comp (f := fun q => (D.pos k q,D.K k q)) (x := p) (of_c1 hh) (hp.pair hk)

end Flows.Billiards3D.Front.Rotation.Transport.Disk
