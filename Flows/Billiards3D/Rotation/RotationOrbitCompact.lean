import Flows.Billiards3D.Rotation.RotationOrbitFlow
import Flows.Billiards3D.Transport.EndLocalSlice

/-! # Closed restrictions on retained sections -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Guard
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a u : E2} {r d L h : ℝ}
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {t σ e θ ε : ℝ} {n : ℕ} {x : X}

/-- Continuity of the outgoing cosine.
Separation of the lifted balls fixes the contact label locally. -/
theorem continuous_cosine (ha : T.Adm P) :
    ContinuousOn (fun x : X => ⟪x.2,T.nrm x.1⟫) T.M := by
  intro x hx
  obtain ⟨_,i,w,hi,_⟩ := hx
  have h : Continuous fun y : X => ⟪y.2,(T.radius i)⁻¹ • (y.1-T.ctr i w)⟫ := by fun_prop
  refine h.continuousWithinAt.congr_of_eventuallyEq ?_ (by rw [nrm_eq hi])
  filter_upwards [ha.const.sep.eventually_obs hi] with y hy
  rw [nrm_eq hy]

/-- Closed section with a prescribed positive cosine. -/
theorem closed_section (ha : T.Adm P) (hs : 0 < σ) :
    IsClosed {y : J | previous P y.1 ∈ T.MPos ∧
      σ ≤ ⟪y.1.2,T.nrm (previous P y.1).1⟫} := by
  have hp : Continuous (fun y : J => previous P y.1) := by unfold previous; fun_prop
  have he : {y : J | previous P y.1 ∈ T.MPos ∧ σ ≤ ⟪y.1.2,T.nrm (previous P y.1).1⟫} =
      (fun y : J => previous P y.1) ⁻¹'
        (T.M ∩ (fun x : X => ⟪x.2,T.nrm x.1⟫) ⁻¹' Ici σ) := by
    ext y
    exact ⟨fun h => ⟨MPos_subset_M h.1,h.2⟩,
      fun h => ⟨mem_MPos_iff.mpr ⟨h.1,hs.trans_le h.2⟩,h.2⟩⟩
  rw [he]
  exact ((continuous_cosine ha).preimage_isClosed_of_isClosed isClosed_M isClosed_Ici).preimage hp

/-- Transverse plane within the free region. -/
def planeSlice (T : Table) (F : Plane) (t ε : ℝ) : Set J :=
  {y | ‖y.1.2‖ = 1 ∧ (∀ i w, T.radius i + ε ≤ ‖y.1.1 - T.ctr i w‖) ∧
    y.2 ≤ t ∧ ⟪y.1.1,F.N⟫ = ⟪F.q,F.N⟫ ∧ 1/2 ≤ ⟪y.1.2,F.N⟫}

/-- Closed plane restrictions. -/
theorem closed_plane (T : Table) (F : Plane) (t ε : ℝ) :
    IsClosed (planeSlice T F t ε) := by
  have h : IsClosed {y : J | ∀ i w, T.radius i + ε ≤ ‖y.1.1 - T.ctr i w‖} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun w =>
      isClosed_le continuous_const (by fun_prop)
  exact (isClosed_eq (by fun_prop : Continuous fun y : J => ‖y.1.2‖) continuous_const).inter
    (h.inter ((isClosed_le continuous_snd continuous_const).inter
      ((isClosed_eq (by fun_prop : Continuous fun y : J => ⟪y.1.1,F.N⟫) continuous_const).inter
        (isClosed_le continuous_const (by fun_prop : Continuous fun y : J => ⟪y.1.2,F.N⟫)))))

/-- The plane restrictions put every point in the physical domain. -/
theorem plane_slice {K : Set J} (he : 0 < ε) (hk : K ⊆ planeSlice T F t ε) (σ : ℝ) :
    EndLocal.Slice T P true t σ K := by
  refine ⟨F.N,⟪F.q,F.N⟫,F.unit,?_⟩
  intro y hy
  obtain ⟨hp,hb,hw⟩ := hk hy
  have hr (i w) := (lt_add_of_pos_right _ he).trans_le (hb i w)
  exact ⟨⟨mem_config_iff.mpr (fun i w => (hr i w).le),hp,
    fun i w hh => ((hr i w).ne' hh).elim⟩,hr,hw⟩

end Flows.Billiards3D.Front.Rotation
