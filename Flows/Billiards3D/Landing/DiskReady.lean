import Flows.Billiards3D.Landing.DiskReadyInputs
import Flows.Billiards3D.Landing.DiskSumDecay

/-! # Uniform disk approximations on recent heirs -/

open Billiard3D MeasureTheory Set Metric Flows.Framework
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Motion

variable {T : Table} {P : Params} {h K N : ℝ}

/-- Simultaneous plane and angular scales.
The cubic angular scale meets the relative bound for rotation as well
as the absolute bounds for smoothing. -/
theorem disk_scales {ε δ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hd : 0 < δ) (hd' : δ ≤ ε) :
    0 < ε*δ^3 ∧ ε*δ^3 ≤ ε*δ ∧ ε*δ^3 ≤ ε := by
  have hu := hd'.trans hε'
  have he : ε*δ^3 ≤ ε*δ := mul_le_mul_of_nonneg_left
    (by simpa using pow_le_pow_of_le_one hd.le hu (by decide : 1 ≤ 3)) hε.le
  exact ⟨by positivity,he,he.trans (mul_le_of_le_one_right hε.le hu)⟩

/-- Uniform approximation on a recent heir.
Choose the kernel bound, the enlargement for rotation and the two scale
thresholds before applying the partition estimate. -/
theorem disk_ready (hT : T.FiniteHorizon) (ha : T.Adm P) (hr : room P h)
    (hd : P.δ ≤ h/8) (hk : 0 ≤ K) (hn : 0 ≤ N) (hp : DiskPartition)
    (ht : ∀ C, 0 < C → DiskTilt hT P h K C) :
    ∃ ε A B H : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < A ∧ 0 < B ∧ 0 < H ∧
      ∀ ℓ, Recent T P ℓ → Lip K ℓ → ∀ f : E3 × E3 → ℝ,
        HolderControl (fun x : ℓ.leaf => f x) P.γ N → DiskApprox hT P ℓ f h ε A B H := by
  obtain ⟨C,hC,hp⟩ := hp
  obtain ⟨R,r,A,hR,h₁,hA,ht⟩ := ht C hC
  obtain ⟨d,H,h₂,hH,hsm⟩ := smoothed_on_plane ha hT hr hk hC
  obtain ⟨B,hB,hw⟩ := hp P h K R N hk hR.le hn
  let ε := min 1 (min r d)
  have hε : 0 < ε := by unfold ε; positivity
  have hu : ε ≤ 1 := min_le_left _ _
  have hu₁ : ε ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hu₂ : ε ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,A,B*(2+A),B*(H/ε^6),hε,hu,hA,by positivity,by positivity,?_⟩
  intro ℓ hℓ hL f hf
  obtain ⟨F,hq,hp⟩ := plane_at (ℓ.pos 0 + h • ℓ.vel 0) (ℓ.vel 0) (ℓ.norm_vel _)
  have hF : Centered P ℓ F h := ⟨hℓ.heir.std.isGen.graph,hp,by rw [hq,hp],hd⟩
  intro δ hδ hδ'
  let e := ε*δ^3
  obtain ⟨he,hrel,he'⟩ := disk_scales hε hu hδ hδ'
  obtain ⟨s,c,m,ψ,κ,hc,hz,hw',hs,herr⟩ :=
    hw ℓ F f hF hℓ.heir.std.toIsStdPair hL hf δ e hδ (hδ'.trans hu) he (he'.trans hu)
  have hin (z) (h : z ∈ s) : ball z δ ⊆ domain F ℓ :=
    (ball_subset_ball (le_mul_of_one_le_left hδ.le hR.le)).trans (hz z h)
  refine hℓ.disk_heir ha hr hF hL hk hδ (hδ'.trans hu) hε hu rfl hA.le hH.le hc hin hw' herr ?_ ?_
  · intro z hj
    exact hsm ℓ hℓ hL F hF z δ e hδ (hδ'.trans hu₂) he (he'.trans hu₂)
      (hin z hj) (m z) ψ κ (hw' z hj)
  intro z hj
  obtain ⟨hk',hm,hb⟩ := hs z hj
  exact ht ℓ hℓ hL F hF z δ e hδ (hδ'.trans hu₁) he
    (hrel.trans (mul_le_mul_of_nonneg_right hu₁ hδ.le)) (hz z hj)
    (m z) ψ κ (hw' z hj) hk' hm hb

end Flows.Billiards3D.Front.Rotation
