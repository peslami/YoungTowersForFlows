import Flows.Billiards3D.Transport.GuardTilt
import Flows.Billiards3D.Transport.GuardGrowth

/-! # Normalized grazing loss at every collision index -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table Rotation Collision
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

/-- Transfer of an arbitrary phase set to the starting plane. -/
theorem transfer {q p : E2 → E3} {z : E2} {r d L K B : ℝ} {A : Set E2} {S : Set (Phase)}
    (hs : Surface P q p z d L) (hq : Realized T P q p z d r K B) (hr : r < d)
    (ha : MeasurableSet A) (hm : MeasurableSet S)
    (hsub : ∀ u ∈ ball z r, u ∈ A → (q u,p u) ∈ S) :
    ∃ ℓ, Starts T P ℓ ∧ ℓ.bdry ≤ B/r ∧
      ENNReal.ofReal (volume.real (ball z r ∩ A) / volume.real (ball z r)) ≤ ℓ.meas S := by
  obtain ⟨O,ho,hp,hready,_,hb,hphase,harea⟩ := hq
  let m := patch O q z d r
  let Y := backCoord O q z d
  have hd : m.D ⊆ coord O q z '' ball z d := image_mono (ball_subset_ball hr.le)
  have hy : ContinuousOn Y m.D := fun _ hu =>
    ((hs.inverse ho).2.2 _ (hd hu)).continuousAt.continuousWithinAt
  have hg := hp.isStdPairOf.isGen.toIsGenStdPair
  refine ⟨m,Or.inl ⟨hp,hready⟩,hb,?_⟩
  rw [area_eq hg hy harea ha,StdPair.meas,Measure.map_apply_of_aemeasurable hg.aemeasurable_phase hm]
  apply measure_mono
  rintro ξ ⟨⟨u,hu,rfl⟩,hx⟩
  rw [mem_preimage,show Y (coord O q z u) = u from hs.back ho (ball_subset_ball hr.le hu)] at hx
  rw [mem_preimage,(hphase u hu).2]
  exact hsub u hu hx

/-- Loss for normalized plane area at each positive collision index. -/
theorem plane_growth (hT : T.Adm P) (ha : Small T P)
    {A B K : ℝ} (hB : 0 ≤ B) (hg : Growth T P A B K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q p : E2 → E3} {z : E2} {r d L J D : ℝ} {U : Set E2},
      Surface P q p z d L → Realized T P q p z d r J D → r < d → r ∈ Ioc (0:ℝ) 1 →
      ∀ n : ℕ, 1 ≤ n → ∀ σ ∈ Ioc (0:ℝ) (1/2), MeasurableSet U →
      (∀ u ∈ ball z r, u ∈ U → globalCut T P σ (sectionAt T P n (q u,p u)) ≠ 1) →
      volume.real (ball z r ∩ U) / volume.real (ball z r) ≤ C*(1+D)*σ/r := by
  obtain ⟨C,hc,h⟩ := growth_loss hT ha hB hg
  refine ⟨C,hc,?_⟩
  intro q p z r d L J D U hs hq hr h₁ n hn σ hσ hu hl
  let S := {x | globalCut T P σ (sectionAt T P n x) ≠ 1}
  have hm : MeasurableSet S := (measurableSet_eq_fun
    ((globalCut_meas T P σ).comp (section_meas T P n)) measurable_const).compl
  obtain ⟨ℓ,hℓ,hb,ht⟩ := transfer hs hq hr hu hm hl
  have hp := hℓ.pre.std.toIsGenStdPair.bdry_nonneg
  have h₂ := hσ.1
  have h₃ := h₁.1
  have hh := ht.trans (h ℓ hℓ n hn σ hσ)
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh).trans ?_
  rw [show C*(1+D)*σ/r = C*σ*(1/r+D/r) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_div_self zero_le_one h₃ h₁.2) hb)
    (mul_nonneg hc h₂.le)

end Flows.Billiards3D.Front.Guard
