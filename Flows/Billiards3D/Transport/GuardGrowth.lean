import Flows.Billiards3D.Transport.GuardSection

/-! # Grazing after an arbitrary number of collisions -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

open Motion
variable {G : Coll} {s : G.ι → ℝ} {n : ℕ}

open Collision
variable {A B K : ℝ}

/-- Grazing at every positive index, measured on the parent.
The total weighted boundary is controlled independently of the index. -/
theorem growth_loss (hT : T.Adm P) (ha : Small T P) (hB : 0 ≤ B)
    (hg : Growth T P A B K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ℓ, Starts T P ℓ → ∀ n : ℕ, 1 ≤ n →
      ∀ σ ∈ Ioc (0:ℝ) (1/2),
      ℓ.meas {x | globalCut T P σ (sectionAt T P n x) ≠ 1} ≤
        ENNReal.ofReal (D*σ*(1+ℓ.bdry)) := by
  obtain ⟨C,hc,h⟩ := heir_loss hT ha
  refine ⟨C*B,by positivity,?_⟩
  intro ℓ hl n hn σ hσ
  obtain ⟨G,s,hG,hp,hs,hm,hb⟩ := hg ℓ hl n hn
  let S := {x | globalCut T P σ x ≠ 1}
  have hd : MeasurableSet S :=
    (measurableSet_eq_fun (globalCut_meas T P σ) measurable_const).compl
  have hσ' := hσ.1
  change ℓ.meas (sectionAt T P n ⁻¹' S) ≤ _
  rw [section_mass hT hl.pre hG hp hs (fun i => ⟨_,(hm i).2⟩) hd,flatMeasColl,Measure.sum_apply _ hd]
  calc
    _ ≤ ∑' j, ENNReal.ofReal (C*σ) *
        (ENNReal.ofReal (G.p j) * ENNReal.ofReal (G.pair j).bdry) := by
      refine tsum_le_tsum fun j => ?_
      rw [smul_apply,smul_eq_mul,(hp j).flatMeas_apply hT hd,mul_left_comm,
        ← ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_of_nonneg_left (h _ (hp j) _ hσ.1 hσ.2) zero_le
    _ ≤ ENNReal.ofReal (C*σ) * ENNReal.ofReal (B*(1+ℓ.bdry)) := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hb zero_le
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

end Flows.Billiards3D.Front.Guard
