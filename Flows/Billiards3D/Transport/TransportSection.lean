import Flows.Billiards3D.Transport.TransportSpatial
import Flows.Billiards3D.Fronts.FrontCharts

/-! # The moving frame over a timed descendant -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x : X} {σ r t : ℝ} {initial : Bool}
    {K : Set J} {a : J} {n : E3}
open ContinuousLinearMap
local notation "Frame" => E2 →L[ℝ] E3
variable {f : E2 → J} {ψ : E2 → E2} {u : E2} {A : Frame}

open Angular
variable {m : StdPair}

/-- Evaluation on the section graph. -/
theorem timed_frame (hm : T.IsPair P m) (hu : u ∈ m.D)
    (hf : DifferentiableAt ℝ f (ψ u)) (hp : DifferentiableAt ℝ ψ u)
    (he : ∀ᶠ v in 𝓝 u, f (ψ v) = (T.xf P.sf m.toStdGraph v,t-height T P m v)) (w : E2) :
    spatial f (ψ u) (fderiv ℝ ψ u w) = m.dpos u w - height T P m u • m.dvel u w ∧
    spin f (ψ u) (fderiv ℝ ψ u w) = m.dvel u w := by
  obtain ⟨h₁,h₂⟩ := frame_comp hf hp w
  have hd := hm.std.isGen.graph.contDiffAt_of_mem hu
  have hc := hf.comp u hp
  have hv : (fun v => ((f ∘ ψ) v).1.2) =ᶠ[𝓝 u] m.vel :=
    he.mono fun v hv => by dsimp only; rw [Function.comp_apply,hv]; rfl
  have hq : (fun v => ((f ∘ ψ) v).1.1 + (t-((f ∘ ψ) v).2) • ((f ∘ ψ) v).1.2)
      =ᶠ[𝓝 u] m.pos := by
    filter_upwards [he] with v hv
    rw [Function.comp_apply,hv]
    change (m.pos v + (P.sf-T.back (m.phase v)) • m.vel v) +
      (t-(t-height T P m v)) • m.vel v = _
    rw [height,sub_sub_cancel,add_assoc,← add_smul,sub_add_sub_cancel,sub_self,zero_smul,add_zero]
  have hh := hc.hasFDerivAt.fst.snd.unique
    ((StdGraph.hasFDerivAt_vel hd).congr_of_eventuallyEq hv)
  have hw : spin (f ∘ ψ) u w = m.dvel u w := DFunLike.congr_fun hh w
  have hy := fixed_position hc t w
  rw [hq.fderiv_eq,(StdGraph.hasFDerivAt_pos hd).fderiv,hw,Function.comp_apply,he.self_of_nhds,
    sub_sub_cancel] at hy
  exact ⟨h₁.symm.trans (eq_sub_of_add_eq hy.symm),h₂.symm.trans hw⟩

/-- Curvature of a descendant on the shifted section. -/
def sectionK (T : Table) (P : Params) (m : StdPair) (u : E2) : End3 :=
  liftMat (T.Bf P.sf m.toStdGraph u)

/-- The shifted curvature acts on the spatial part of the frame. -/
theorem section_action (ha : T.Adm P) (hm : T.IsPair P m) (hu : u ∈ m.D) (w : E2) :
    sectionK T P m u (m.dpos u w - height T P m u • m.dvel u w) = m.dvel u w := by
  obtain ⟨y,B,hy⟩ := (hm.hasPast ha).past u hu
  have hs := P.sf_pos
  have ht := P.sf_pos.le.trans hy.le
  have h₁ := (Uop_Uop_sub (hy.isUnit ht) (hy.isUnit hs.le)).1
  rw [← hy.curv] at h₁
  change Uop (P.sf-T.back (m.phase u)) (m.B u : Mat) _ = _
  rw [height,← neg_sub P.sf,neg_smul,sub_neg_eq_add,← StdGraph.B_dpos]
  exact Uop_apply_add h₁ _

end Flows.Billiards3D.Front.Rotation.Transport
