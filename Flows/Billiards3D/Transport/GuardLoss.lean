import Flows.Billiards3D.Transport.GuardGlobal

/-! # The retained and removed parts of a section chart -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

open Collision

/-- The global cutoff forces incidence away from grazing. -/
theorem incidence (hσ : 0 < σ) (hp : ‖x.2‖ = 1) {i : Fin T.k} {z : Fin 3 → ℤ}
    (j : Hit (T.ctr i z) (T.radius i) x) (ht : j.τ ≤ P.τmax)
    (hc : globalCut T P σ x ≠ 0) :
    tanH (T.ctr i z) (T.radius i) x < -σ ∧
      (T.radius i)⁻¹ * Real.sqrt σ ≤ -⟪x.2,j.normal⟫ := by
  let S : Finset (BallId T) := {(i,z)}
  exact retained hσ (show (i,z) ∈ S from Finset.mem_singleton_self _) hp j ht
    ((lt_of_le_of_ne (globalCut_range T P σ x).1 hc.symm).trans_le (globalCut_le P σ S x)).ne'

/-- Every loss lies in the two-sided grazing slab. -/
theorem loss (hσ : 0 < σ) (hc : globalCut T P σ x ≠ 1) :
    x ∈ Slab T P (2*σ) := by
  have hn : ∃ b, factor T P σ b x ≠ 1 := by
    by_contra! h
    apply hc
    rw [globalCut_eq (S := ∅) (fun b hb => (hb (h b)).elim)]
    simp [cut]
  obtain ⟨b,hb⟩ := hn
  obtain ⟨ha,hs,ht⟩ := removed hσ hb
  exact ⟨b.1,b.2,ha.le,by linarith [P.sf_pos],by linarith [P.sf_pos]⟩

/-- Mass of the removed set on every heir. -/
theorem heir_loss (h : T.Adm P) (ha : Small T P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ : StdPair, T.IsPair P ℓ → ∀ σ : ℝ, 0 < σ → σ ≤ 1/2 →
      ℓ.chartMeas {u | globalCut T P σ (T.xf P.sf ℓ.toStdGraph u) ≠ 1} ≤
        ENNReal.ofReal (C*σ*ℓ.bdry) := by
  obtain ⟨C,hC,hg⟩ := chart_grazing h ha
  refine ⟨2*C,by positivity,fun ℓ hp σ hs hu => ?_⟩
  have hh := hg ℓ hp (2*σ) (by positivity) (by linarith)
  rw [show 2*C*σ = C*(2*σ) by ring]
  exact le_trans (measure_mono (fun u hx => loss hs hx)) hh

end Flows.Billiards3D.Front.Guard
