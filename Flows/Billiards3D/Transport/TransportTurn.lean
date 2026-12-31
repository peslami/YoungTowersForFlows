import Flows.Billiards3D.Transport.TransportRay

/-! # Normal transport at each collision -/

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

/-- The normal factor is the one on the physical branch. -/
theorem Ready.exit (h : D.Ready U) (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (hi : D.T.IsCol (D.pos k p) i z (D.T.tau1 (D.pos k p))) :
    let j := hit hi
    D.pos (k+1) p = Angular.exit U.Q j ∧
    D.N k p = Angular.normal (D.T.radius i)⁻¹ j.normal (D.pos k p).2 j.τ U.Q.sf (D.K k p) := by
  intro j
  have hs := U.sf.trans (congrArg (fun P : Params => P.sf) h.params.symm)
  obtain ⟨ho,he,_⟩ := h.omega hu hl k
  have hh := MPos_subset_M (post_mem_MPos (h.adm.const.flight _ ho).1 ho.2.1)
  constructor
  · rw [he,Angular.exit,hs,Fb,Table.F,h.adm.const.sep.flow_eq D.P.sf_lt_τmin hh,post_eq hi]
    simp [j,Hit.state,flow0]
  have hn : D.T.nrm (D.contact k p) = j.normal := nrm_eq hi.2.1
  have hk : obstacleK D.T (D.contact k p) = (D.T.radius i)⁻¹ := obstacleK_eq hi.2.1
  rw [N,hn,hk,hs]
  rfl

/-- Contraction and perpendicularity. -/
theorem Ready.step (h : D.Ready U) (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (hc : p ∈ closure (D.live k)) :
    ‖D.N k p‖ ≤ Angular.factor U.Q ∧
      ∀ v : E3, ⟪v,(D.pos k p).2⟫ = 0 → ⟪D.N k p v,(D.pos (k+1) p).2⟫ = 0 := by
  have ho := (h.omega hu hl k).1
  obtain ⟨i,z,hi⟩ := isCol_tau1 (h.adm.const.flight _ ho).1
  obtain ⟨he,hn⟩ := h.exit hu hl hi
  obtain ⟨_,_,hs,hz,hK⟩ := cone_data (h.cone hu hl hc)
  have H := Angular.one_step (K := D.K k p) (hit hi) (D.T.radius_pos i) ho.2.1 hi.inner_normal_neg
    (h.flight hu hl k) hs hz (fun v hv => (hK v hv).1)
  rw [hn,he]
  exact ⟨H.1,fun v hv => (H.2 v hv).2.2.2⟩

/-- The first angular vector is tangent to the unit sphere. -/
theorem Ready.perp_initial (h : D.Ready U) (hu : p.1 ∈ ball D.z D.δ)
    (hl : p.2 ∈ Ioo (0:ℝ) 1) :
    ⟪D.angle 0 p,(D.pos 0 p).2⟫ = 0 := by
  have hg := h.regular.small _ hu
  have H : ∀ᶠ l : ℝ in 𝓝 p.2, ‖l • D.a‖ ≤ 1/4 := by
    have hc : Continuous (fun l : ℝ => ‖l • D.a‖) := by fun_prop
    exact hc.continuousAt.eventually (ge_mem_nhds
      ((h.inside hl).trans_le (h.aperture.2.trans h.radius.2)))
  have hd := parameter_deriv D.F (Rotation.inside hg H.self_of_nhds)
  have he := hd.inner ℝ hd
  have hh : ∀ᶠ l : ℝ in 𝓝 p.2, ⟪velocity D.F D.g (l • D.a) p.1,
      velocity D.F D.g (l • D.a) p.1⟫ = 1 := by
    filter_upwards [H] with l h₁
    rw [real_inner_self_eq_norm_sq,velocity,(unit D.F (Rotation.inside hg h₁)).1,one_pow]
  have hz := he.unique ((hasDerivAt_const _ (1:ℝ)).congr_of_eventuallyEq hh)
  rw [real_inner_comm (velocity _ _ _ _)] at hz
  simp only [angle,pos,sectionMap,History.raw,state,↓reduceIte]
  rw [real_inner_comm]
  linarith

end Disk
end Flows.Billiards3D.Front.Rotation.Transport
