import Flows.Billiards3D.Visibility.FlightLift
import Flows.Billiards3D.LocalErgodicity.Invariant
import Flows.Billiards3D.LocalErgodicity.Sampling
/-! # Propagating names along a graph with closed walks of lengths two and three -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Visibility
open Patch ChartFlux Table Hopf
local notation "X" => E3 × E3
variable {T : Table} {w u : Orbit T} {n : ℕ} {A : Set (X)}

/-- The labels of the two walks need not be distinct. -/
theorem common_name {ι D : Type*} {R : ι → ι → Prop}
    (conn : ∀ i j, Relation.ReflTransGen R i j)
    (cyc : ∃ i j k, R i j ∧ R j i ∧ R j k ∧ R k i)
    (f : ι → ℕ → D) (step : ∀ i j, R i j → ∀ l, f i (l+1) = f j l) :
    ∃ d, ∀ i l, f i l = d := by
  obtain ⟨i,j,k,hij,hji,hjk,hki⟩ := cyc
  have two (l) : f i (l+1+1) = f i l := (step i j hij _).trans (step j i hji l)
  have three (l) : f i (l+1+1+1) = f i l :=
    (step i j hij _).trans ((step j k hjk _).trans (step k i hki l))
  have base (l : ℕ) : f i l = f i 0 := by
    induction l with
    | zero => rfl
    | succ l ih => exact (two (l+1)).symm.trans ((three l).trans ih)
  refine ⟨f i 0,fun u => ?_⟩
  induction conn i u with
  | refl => exact base
  | tail _ h ih => exact fun l => (step _ _ h l).symm.trans (ih _)

theorem iter_periodic (hp : IsPeriodic A) (T : Table) (l : ℕ) :
    IsPeriodic (T.F^[l] ⁻¹' A) := by
  intro d x
  simp only [mem_preimage,iterate_F_tshift,hp d]

theorem iter_full (hT : T.FiniteHorizon) (hm : MeasurableSet A) (hp : IsPeriodic A)
    (hf : ∀ᵐ x ∂T.mu, x ∈ A) (l : ℕ) : ∀ᵐ x ∂T.mu, T.F^[l] x ∈ A := by
  rw [ae_iff]
  change T.mu (T.F^[l] ⁻¹' Aᶜ) = 0
  rw [mu_iter hT hm.compl (fun a x => not_congr (hp a x))]
  exact ae_iff.mp hf

/-- The assertion on the destination must be periodized before its inverse image
is taken. The first collision can be on a noncentral lift. -/
theorem next_name (hT : T.FiniteHorizon) (hm : MeasurableSet A) (hp : IsPeriodic A)
    {P : Prop} {j : Fin T.k} (h : ∀ᵐ x ∂T.mu, x ∈ T.onO (j,0) → (x ∈ A ↔ P)) :
    ∀ᵐ x ∂T.mu, T.F x ∈ OnLabel T j → (T.F x ∈ A ↔ P) := by
  let B := {x | x ∈ OnLabel T j → (x ∈ A ↔ P)}
  have hb : MeasurableSet B := by
    have hn : MeasurableSet {x | x ∈ A ↔ P} := by
      by_cases e : P
      · simp only [e,iff_true];exact hm
      simp only [e,iff_false]
      exact hm.compl
    have e : B = (OnLabel T j)ᶜ ∪ {x | x ∈ A ↔ P} := by
      ext x
      simp only [B,mem_ofPred_eq,mem_union,mem_compl_iff,imp_iff_not_or]
    rw [e]
    exact (label_meas _ _).compl.union hn
  have hper : IsPeriodic B := by
    intro a p
    simp only [B,mem_ofPred_eq,label_periodic T j a,hp a]
  have hf : ∀ᵐ x ∂T.mu, x ∈ B := by
    filter_upwards [central_ae hT,h] with x hx hh ho
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain rfl := (label_central hi).mp ho
    exact hh hi
  exact iter_full hT hb hper hf 1
end Flows.Billiards3D.Section.Polygon.Visibility
end
