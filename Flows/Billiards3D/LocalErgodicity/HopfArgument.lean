import Flows.Billiards3D.LocalErgodicity.Sampling

/-! # Invariant indicators agree along every chain on a single prescribed core -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u v : Orbit T} {e t α k b B r C : ℝ}
local notation "X" => E3 × E3
variable {x y z : X} {Y Z Q : Set (X)}

local notation "m" => T.muFlat (offset T)
variable {A : Set (X)}
namespace Hopf

def consistent (T : Table) (A : Set (X)) : Set (X) :=
  regularSection T ∩ {x | sectionIterate T 1 x ∈ A ↔ x ∈ A}

theorem consistent_meas (hT : T.FiniteHorizon) (hm : MeasurableSet A) :
    MeasurableSet (consistent T A) := by
  have h := hm.preimage (sectionIterate_meas T 1)
  have e : consistent T A = regularSection T ∩
      ((sectionIterate T 1 ⁻¹' A ∩ A) ∪ (sectionIterate T 1 ⁻¹' Aᶜ ∩ Aᶜ)) := by
    ext x
    simp only [consistent,mem_inter_iff,mem_union,mem_preimage,mem_compl_iff,mem_ofPred_eq]
    tauto
  rw [e]
  exact (regularSection_meas hT).inter ((h.inter hm).union (h.compl.inter hm.compl))

theorem consistent_periodic (hT : T.FiniteHorizon) (hp : IsPeriodic A) :
    IsPeriodic (consistent T A) := by
  intro a p
  rw [consistent,mem_inter_iff,mem_inter_iff,regularSection_periodic hT]
  refine and_congr_right ?_
  rintro ⟨w,rfl⟩
  simp only [mem_ofPred_eq,sectionIterate_lift hT,sectionIterate_eq hT,zero_add,hp a]

theorem invariant (hT : T.FiniteHorizon) (h : x ∈ sectionCore T (consistent T A)) (j : ℤ) :
    sectionIterate T j x ∈ A ↔ x ∈ A := by
  obtain ⟨w,rfl⟩ := h.1
  have step (i : ℤ) : w.atSection (i+1) ∈ A ↔ w.atSection i ∈ A := by
    rw [← sectionIterate_at hT]
    exact ((sectionCore_iff hT w).mp h i).2
  rw [sectionIterate_eq hT]
  induction j using Int.induction_on with
  | zero => rfl
  | succ i ih => exact (step _).trans ih
  | pred i ih =>
    have g := step (-(i:ℤ)-1)
    rw [sub_add_cancel] at g
    exact g.symm.trans ih

end Hopf
open Hopf

theorem hopf (hT : T.FiniteHorizon) (hm : MeasurableSet A) (hp : IsPeriodic A)
    (hi : ∀ᵐ x ∂m, sectionIterate T 1 x ∈ A ↔ x ∈ A) :
    ∃ Y : Set (X), MeasurableSet Y ∧ IsPeriodic Y ∧ (∀ᵐ x ∂m, x ∈ Y) ∧
      ∀ x y, Chain T Y x y → (x ∈ A ↔ y ∈ A) := by
  have := Table.isProbabilityMeasure_muFlat (offset_separation hT) (offset_lt hT) hT
  obtain ⟨ε,he,hε⟩ := ENNReal.exists_pos_sum_of_countable one_ne_zero ℕ
  choose W hw hwp hs δ hδ hd using fun n =>
    approx_set (μ:=m) hm hp (ENNReal.coe_pos.mpr (he n)).ne'
  obtain ⟨J,hJ⟩ := sample_times δ hδ
  have hf : (∑' n, (m) (W n)ᶜ) ≠ ∞ :=
    ((tsum_le_tsum (show (fun n => (m) (W n)ᶜ) ≤ fun n => (ε n : ℝ≥0∞) from hs)).trans_lt (hε.trans ENNReal.one_lt_top)).ne
  let Y := sectionCore T (consistent T A) ∩ sampleSet T J W
  have hc := consistent_meas hT hm
  have hcp := consistent_periodic hT hp
  refine ⟨Y,(sectionCore_meas hT hc).inter (sample_meas hT J hw),
    (fun a x => and_congr (sectionCore_periodic hT hcp a x) (sample_periodic hT J hwp a x)),
    (sectionCore_ae hT hc hcp ((regularSection_ae hT).and hi)).and (sample_ae hT J hw hwp hf),?_⟩
  intro x y h
  apply Iff.of_eq
  refine h.constant (f:=fun z => z ∈ A) ?_
  rintro x hx y hy ⟨w,u,back,j,a,d,hl,rfl,rfl⟩
  obtain ⟨D,r,hD,hr,hf⟩ := hl.flat hT j
  obtain ⟨n,⟨hw',hu'⟩,hs'⟩ := (((hx.2.2 back).and (hy.2.2 back)).and (hJ _ _ hD hr)).exists
  apply propext
  let k := signedIndex back (J n)
  rw [← invariant hT hx.1 k,← invariant hT hy.1 k,sectionIterate_lift hT,sectionIterate_lift hT,hp,hp]
  rw [sectionIterate_lift hT,hwp] at hw' hu'
  exact hd n _ hw' _ hu' ((hf _).trans_lt hs')
end Flows.Billiards3D.Section.Polygon
end
