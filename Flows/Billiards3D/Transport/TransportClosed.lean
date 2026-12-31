import Flows.Billiards3D.Transport.TransportCone

/-! # Pointwise transverse bounds on timed descendants -/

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

variable {l K M C : ℝ} {m : StdPair} {ψ : E2 → E2} {u : E2}

variable {Q : Params}

/-- Transverse data at a label. -/
def jet (D : Disk) (k : ℕ) (p : Label) :=
  ((D.pos k p).2,D.A k p,recover (D.A k p),D.K k p)

/-- The derivative in a descendant chart is in the cone. -/
theorem Leaf.cone (h : D.Leaf l k K M C m ψ) (ha : D.T.Adm D.P)
    (hu : u ∈ m.D) (hf : DifferentiableAt ℝ (D.sectionMap k l) (ψ u))
    (hq : Q.a ≤ D.P.a) (hz : D.P.sf⁻¹ ≤ Q.Z) :
    D.jet k (ψ u,l) ∈ coneSet Q := by
  obtain ⟨_,ho,hr,he⟩ := h.recovery ha hu hf
  obtain ⟨t,ht⟩ := h.time
  have hp : (D.pos k (ψ u,l)).2 = m.vel u := congrArg (fun y : J => y.1.2) (ht u hu)
  have hk : ‖sectionK D.T D.P m u‖ ≤ Q.Z := by
    apply le_trans _ hz
    exact ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr D.P.sf_pos.le)
      (fun w => (sectionK_flights ha h.pair hu w).1)
  obtain ⟨hs,h₁,h₂,_⟩ := h.pair.B_section ha hu
  rw [jet,hp,he]
  refine cone_mem (m.norm_vel u) hk hs h₁ (fun v hv =>
    (mul_le_mul_of_nonneg_right hq (sq_nonneg ‖v‖)).trans (h₂ v hv)) (recover_kill ho)
    (fun v hv => ?_)
  exact (congrArg (D.A k (ψ u,l)) (hr v hv).2).trans (hr v hv).1

/-- The derivative is locally Lipschitz at regular labels. -/
theorem SmoothAt.jet (h : D.SmoothAt k p) (hi : Function.Injective (D.A k p)) :
    LocalLip (D.jet k) p := by
  obtain ⟨ha,_,hr,hk⟩ := History.Smooth.frames h hi
  exact (of_c1 h.1.fst.snd).pair (ha.pair (hr.pair hk))

/-- Extension from almost every ray to every regular ray. -/
theorem Atlas.cone (h : D.Atlas K M C) (ha : D.T.Adm D.P) (hM : 0 ≤ M)
    (hl : p.2 ∈ Ioo (0:ℝ) 1) (hu : p.1 ∈ ball D.z D.δ)
    (hk : 0 < k) (hf : D.SmoothAt k p) (hq : Q.a ≤ D.P.a) (hz : D.P.sf⁻¹ ≤ Q.Z) :
    D.jet k p ∈ coneSet Q := by
  obtain ⟨s,hs,L,hL⟩ := hf.jet (h.rank ha hM hl hu hk hf)
  have hc : ContinuousAt (fun v => D.jet k (v,p.2)) p.1 :=
    (hL.continuousOn.continuousAt hs).comp (continuousAt_id.prodMk_nhds continuousAt_const)
  by_contra hh
  have hv := hc.eventually ((closed_cone Q).isOpen_compl.mem_nhds hh)
  obtain ⟨v,⟨hd,m,ψ,hm,u,hu',rfl⟩,h'⟩ := ((h.dense hl hu hk hf).and_eventually hv).exists
  exact h' (hm.cone ha hu' hd hq hz)

end Disk
end Flows.Billiards3D.Front.Rotation.Transport
