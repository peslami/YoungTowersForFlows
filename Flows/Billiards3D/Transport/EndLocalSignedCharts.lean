import Flows.Billiards3D.Rotation.RotationOrbitAtlasReady
import Flows.Billiards3D.Transport.TransportSigned

/-! # A common angular decay rate on the incoming disks -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport

variable {T : Table} {P : Params} {A B C J h L : ℝ}

/-- Choice of the width ratio.
The width decreases more slowly than the angular contraction. -/
theorem angular_rates (U : Disk.Bounds) :
    ∃ θ : ℝ, θ ∈ Ioo (0:ℝ) 1 ∧ Angular.factor U.Q < θ ∧
      Angular.factor U.Q / θ ∈ Ioo (0:ℝ) 1 ∧
      Angular.factor U.Q = θ * (Angular.factor U.Q / θ) := by
  obtain ⟨hp,hq⟩ := Angular.factor_mem U.Q
  obtain ⟨θ,ht,hu⟩ := exists_between hq
  have hθ := hp.trans ht
  exact ⟨θ,⟨hθ,hu⟩,ht,⟨div_pos hp hθ,(div_lt_one hθ).mpr ht⟩,
    (mul_div_cancel₀ _ hθ.ne').symm⟩

/-- For Lemma 22.10. Uniform signed estimates on the incoming disks.
Choose the geometric bounds before the rates and the disk. The aperture
restriction uses the same scale as the radius bound. -/
theorem signed_charts (ha : T.Adm P) (hr : room P h) (hl : 0 ≤ L) (hG : Growth T P A B J)
    (hw : ∀ U : Disk.Bounds, ∃ X Y : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧
      ∀ (D : Disk) {ψ : E2 → ℝ} {κ : ℝ → ℝ}, D.Ready U → Angular.factor U.Q < D.θ →
        Kernels D.z D.δ D.e C D.m ψ κ → ContDiff ℝ 1 κ → ContDiff ℝ 1 D.m →
        tsupport D.m ⊆ ball D.z D.δ →
        Signed D.T D.P D.F D.τ D.g D.z D.a D.δ D.e D.θ
          (Angular.factor U.Q/D.θ) (Angular.factor U.Q) X Y D.m κ) :
    SignedCharts T P h L C := by
  obtain ⟨R,ε,U,hR,hε,hε',hd⟩ := ready_disks ha hr hl hG
  obtain ⟨θ,hθ,ht,hq,heq⟩ := angular_rates U
  obtain ⟨X,Y,hX,hY,hs⟩ := hw U
  refine ⟨R,ε,θ,_,_,X,Y,hR,hε,hθ,hq,Angular.factor_mem U.Q,heq.le,hX,hY,?_⟩
  intro F τ g z a δ e i w hδ he hi hc m ψ κ hk hκ hm hp hb
  have he' : e ∈ Ioc (0:ℝ) δ := ⟨he.1,he.2.trans (mul_le_of_le_one_left hδ.1.le hε')⟩
  exact hs _ (hd F τ g z a δ e i w hδ he' hi hc m hb θ hθ) ht hk hκ hm hp

end Flows.Billiards3D.Front.Rotation.Transport
