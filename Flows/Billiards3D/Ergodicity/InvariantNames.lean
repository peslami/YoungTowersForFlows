import Flows.Billiards3D.Ergodicity.ComponentConstancy
import Flows.Billiards3D.Ergodicity.WalkShifts

/-! # Ergodicity of each positive power from positive transitions and two walks -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Visibility
open Patch ChartFlux Table Hopf
local notation "X" => E3 × E3
variable {T : Table} {w u : Orbit T} {n : ℕ} {A : Set (X)}

/-- Any periodic measurable set whose forward names are constant almost
everywhere on each label is null or full under these graph conditions.
No invariance of the set is required in this statement. -/
theorem global_names (hT : T.FiniteHorizon)
    (conn : ∀ i j, Relation.ReflTransGen (Transition T) i j)
    (cyc : ∃ i j k, Transition T i j ∧ Transition T j i ∧ Transition T j k ∧ Transition T k i)
    (hm : MeasurableSet A) (hp : IsPeriodic A)
    (hc : ∀ i : Fin T.k, ∀ l : ℕ, ∃ P : Prop,
      ∀ᵐ x ∂T.mu, x ∈ T.onO (i,0) → (T.F^[l] x ∈ A ↔ P)) :
    T.mu A = 0 ∨ T.mu A = 1 := by
  have := Table.isProbabilityMeasure_mu hT
  choose bits hb using hc
  have step (i j : Fin T.k) (h : Transition T i j) (l : ℕ) :
      bits i (l+1) = bits j l := by
    have ha := next_name hT (hm.preimage (measurable_F.iterate l)) (iter_periodic hp T l)
      (hb j l)
    obtain ⟨x,⟨hx,hy⟩,hx',hy'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (show 0 < T.mu (T.onO (i,0) ∩ T.F ⁻¹' OnLabel T j) from h).ne'
      (ae_restrict_of_ae ((hb i (l+1)).and ha))
    have e := hx' hx
    rw [Function.iterate_succ_apply] at e
    exact propext (e.symm.trans (hy' hy))
  obtain ⟨P,hP⟩ := common_name conn cyc bits step
  have hall : ∀ᵐ x ∂T.mu, x ∈ A ↔ P := by
    filter_upwards [central_ae hT,ae_all_iff.mpr (fun i => hb i 0)] with x hx h
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (h i hi).trans (Iff.of_eq (hP i 0))
  by_cases h : P
  · right
    have he : A =ᵐ[T.mu] univ := hall.mono fun _ hh => iff_of_true (hh.mpr h) (mem_univ _)
    rw [measure_congr he,measure_univ]
  left
  exact ae_iff.mp (show ∀ᵐ x ∂T.mu, x ∈ Aᶜ from hall.mono fun _ hh hx => h (hh.mp hx)) |>
    fun he => by simpa using he

theorem iter_invariant (hT : T.FiniteHorizon) (hm : MeasurableSet A) (hp : IsPeriodic A)
    (hi : ∀ᵐ x ∂T.mu, T.F^[n] x ∈ A ↔ x ∈ A) (l : ℕ) :
    ∀ᵐ x ∂T.mu, T.F^[n] x ∈ T.F^[l] ⁻¹' A ↔ x ∈ T.F^[l] ⁻¹' A := by
  have hper : IsPeriodic {x | T.F^[n] x ∈ A ↔ x ∈ A} := by
    intro d x
    simp only [mem_ofPred_eq,iterate_F_tshift,hp d]
  filter_upwards [iter_full hT (consistent_set (measurable_F.iterate n) hm) hper hi l]
    with x hx
  rw [mem_preimage,mem_preimage,← Function.iterate_add_apply,add_comm,Function.iterate_add_apply]
  exact hx

theorem periodic_power (hT : T.FiniteHorizon)
    (conn : ∀ i j, Relation.ReflTransGen (Transition T) i j)
    (cyc : ∃ i j k, Transition T i j ∧ Transition T j i ∧ Transition T j k ∧ Transition T k i)
    {n : ℕ} (hn : 0 < n) {A : Set (X)} (hm : MeasurableSet A) (hp : IsPeriodic A)
    (hi : ∀ᵐ x ∂T.mu, T.F^[n] x ∈ A ↔ x ∈ A) :
    T.mu A = 0 ∨ T.mu A = 1 := by
  apply global_names hT conn cyc hm hp
  intro i l
  exact power_component hT hn (hm.preimage (measurable_F.iterate l))
    (iter_periodic hp T l) (iter_invariant hT hm hp hi l) i
end Flows.Billiards3D.Section.Polygon.Visibility
end
