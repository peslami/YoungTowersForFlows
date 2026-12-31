import Flows.Billiards3D.Transport.TransportLeaf
import Flows.Billiards3D.Transport.EndLocalOrbitFrames

/-! # Nondegeneracy on the closure of the retained histories -/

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

/-- Section derivative on the physical disk. -/
def A (D : Disk) (k : ℕ) (p : Label) := spatial (D.sectionMap k p.2) p.1

/-- Velocity derivative on the physical disk. -/
def B (D : Disk) (k : ℕ) (p : Label) := spin (D.sectionMap k p.2) p.1

/-- Regularity jointly in the tilt and the foot. -/
def SmoothAt (D : Disk) (k : ℕ) (p : Label) :=
  Smooth (History.raw D.T D.P D.F D.τ D.g D.z D.a k) p

/-- Smoothness at fixed tilt. -/
theorem SmoothAt.slice (h : D.SmoothAt k p) : ContDiffAt ℝ 1 (D.sectionMap k p.2) p.1 :=
  h.1.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- Density of regular charts at each label. -/
theorem Atlas.dense (h : D.Atlas K M C) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (hu : p.1 ∈ ball D.z D.δ) (hk : 0 < k) (hf : D.SmoothAt k p) :
    ∃ᶠ v in 𝓝 p.1, DifferentiableAt ℝ (D.sectionMap k p.2) v ∧
      ∃ m ψ, D.Leaf p.2 k K M C m ψ ∧ ∃ u ∈ m.D, ψ u = v := by
  have he := h p.2 hl k hk (fun _ _ _ => True) (fun _ _ _ => by simp)
  have hx := volume.dense_of_ae (ae_imp_of_ae_restrict he) p.1
  apply ((mem_closure_iff_frequently.mp hx).and_eventually
    ((isOpen_ball.eventually_mem hu).and (hf.slice.eventually (by simp)))).mono
  rintro v ⟨hv,hv',hd⟩
  obtain ⟨m,ψ,hm,w,hw,e,_⟩ := hv hv'
  exact ⟨hd.differentiableAt one_ne_zero,m,ψ,hm,w,hw,e⟩

/-- The inverse derivative cannot blow up between charts. -/
theorem Atlas.lower (h : D.Atlas K M C) (ha : D.T.Adm D.P) (hM : 0 ≤ M)
    (hl : p.2 ∈ Ioo (0:ℝ) 1) (hu : p.1 ∈ ball D.z D.δ)
    (hk : 0 < k) (hf : D.SmoothAt k p) (w : E2) :
    ‖w‖ ≤ (M * D.P.νs D.P.a ^ k) * ((1+D.P.τmax*D.P.sf⁻¹)*‖D.A k p w‖) := by
  have hc : ContinuousAt (fun v => spatial (D.sectionMap k p.2) v) p.1 := by
    obtain ⟨s,hs,L,hL⟩ := (History.Smooth.basic_frames hf).1
    exact (hL.continuousOn.continuousAt hs).comp
      (continuousAt_id.prodMk_nhds continuousAt_const)
  by_contra! hh
  have hv := (continuousAt_const.mul (continuousAt_const.mul
    (hc.clm_apply continuousAt_const).norm)).eventually (gt_mem_nhds hh)
  obtain ⟨v,⟨hd,m,ψ,hm,u,hu',rfl⟩,h'⟩ := ((h.dense hl hu hk hf).and_eventually hv).exists
  exact (hm.lower ha hM hu' hd w).not_gt h'

/-- Rank two at every regular label. -/
theorem Atlas.rank (h : D.Atlas K M C) (ha : D.T.Adm D.P) (hM : 0 ≤ M)
    (hl : p.2 ∈ Ioo (0:ℝ) 1) (hu : p.1 ∈ ball D.z D.δ)
    (hk : 0 < k) (hf : D.SmoothAt k p) : Function.Injective (D.A k p) := by
  refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
  have he := h.lower ha hM hl hu hk hf w
  rw [hw,norm_zero,mul_zero,mul_zero] at he
  exact norm_le_zero_iff.mp he

end Disk
end Flows.Billiards3D.Front.Rotation.Transport
