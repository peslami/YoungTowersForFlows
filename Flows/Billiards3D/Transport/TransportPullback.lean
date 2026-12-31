import Flows.Billiards3D.Transport.TransportCoordinates
import Flows.Billiards3D.Rotation.RotationOrbitAtlasContraction

/-! # Recovery of physical displacements in chart coordinates -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open History Guard Angular
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3

namespace Disk
variable {D : Disk} {k : ℕ} {p : Label}

variable {U : Bounds} {i : Fin D.T.k} {z : Fin 3 → ℤ}

variable {l L R : ℝ} {m : StdPair} {ψ : E2 → E2} {x : E2} {V : Set E2}

local notation "Map" => E3 →L[ℝ] E2
variable {S : Set E2} {ρ : E2 → Map}

/-- The impact displacement lies in the transverse plane. -/
theorem Ready.tangent_perp (h : D.Ready U) (hl : p.2 ∈ Ioo (0:ℝ) 1) (hc : p ∈ D.live k) :
    ⟪D.tangent k p,(D.pos k p).2⟫ = 0 := by
  have ho := (h.omega hc.1 hl k).1
  obtain ⟨i,z,hi⟩ := isCol_tau1 (h.adm.const.flight _ ho).1
  obtain ⟨_,_,hs,hz,hK⟩ := cone_data (h.cone hc.1 hl (subset_closure hc))
  have H := Angular.one_step (K := D.K k p) (hit hi) (D.T.radius_pos i) ho.2.1 hi.inner_normal_neg
    (h.flight hc.1 hl k) hs hz (fun v hv => (hK v hv).1)
  have hn : D.T.nrm (D.contact k p) = (hit hi).normal := nrm_eq hi.2.1
  have hk : obstacleK D.T (D.contact k p) = (D.T.radius i)⁻¹ := obstacleK_eq hi.2.1
  have hf : D.P.sf = U.Q.sf := (congrArg (fun P : Params => P.sf) h.params).trans U.sf.symm
  rw [tangent,hn,hk,hf]
  exact (H.2 _ (h.angle hc.1 hl hc).1).2.2.1

/-- Pullback by a coordinate chart. -/
theorem Coordinates.pullback (w : D.Coordinates U l k ψ S ρ) (h : D.Ready U)
    (hl : l ∈ Ioo (0:ℝ) 1) (hx : x ∈ S) (hc : (ψ x,l) ∈ D.live (k+1)) :
    D.displacement k (ψ x,l) = fderiv ℝ ψ x (D.projected l k ψ ρ x) := by
  change recover (D.A k (ψ x,l)) (D.tangent k (ψ x,l)) = _
  rcases w with ⟨rfl,rfl,rfl,rfl⟩ | ⟨m,hm,rfl,rfl⟩
  · rw [(at_plane h.regular hc.1 ((h.inside hl).le.trans (h.aperture.2.trans h.radius.2))).2.1,
      fderiv_id]
    rfl
  have hv : (ψ x,l) ∈ D.live k := retained_mono (Nat.le_succ _) hc
  have hf := (h.smooth hv.1 hl (subset_closure hv)).slice.differentiableAt one_ne_zero
  have hp := h.tangent_perp hl hv
  have he : (D.pos k (ψ x,l)).2 = m.vel x := by rw [hm.position hx]; rfl
  rw [he] at hp
  exact ((hm.recovery h.adm hx hf).2.2.1 _ hp).2

end Disk
end Flows.Billiards3D.Front.Rotation.Transport
