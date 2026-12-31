import Flows.Billiards3D.FluxCharts.Rejections
import Flows.Billiards3D.Tangencies.Flux

/-! # Changing origins inside the exceptional family and controlling late times -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {α K h k M ε : ℝ} {ι : Type*}
local notation "X" => E3 × E3
local notation "m" => T.muFlat (offset T)
variable {I : Finset ι} {Q : ι → Set (X)}

/-- The coefficient is uniform in the depth and the threshold. -/
theorem tail_flux (hT : T.FiniteHorizon) (ha : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 0 < k → ∀ N : ℕ,
      (m).real (tailBad T α k (N+1)) ≤ C*k*exp (-α*N) := by
  obtain ⟨C,hC,hf⟩ := single_flux hT
  have ht := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  refine ⟨2*C*(1-exp (-α))⁻¹*exp (-α),by positivity,fun k hk N => ?_⟩
  refine (geometric_tail hT hC hf ha hk (N+1)).trans_eq ?_
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,exp_add]
  ring

/-- Periodicity is needed only for the selected union. The real inequality
used to select each individual member has no dependence on the input state. -/
theorem periodic_exceptional {μ : Measure (X)} {B : Set (X)}
    (hq : ∀ i ∈ I, IsPeriodic (Q i)) :
    IsPeriodic (exceptional μ I Q B ε) := by
  intro v x
  rw [mem_exceptional,mem_exceptional]
  exact exists_congr fun i => and_congr_right fun hi => and_congr_right fun _ => hq i hi v x

def signedIndices (N : ℕ) : Finset (ℕ × Bool) :=
  Finset.range (N+1) ×ˢ Finset.univ

def movedEarly (T : Table) (α k : ℝ) (j : ℕ × Bool) (U : Set (X)) : Set (X) :=
  flightBad T (k*scale α j.1) ∩ undoFlight T j.2 j.1 ⁻¹' U

theorem moved_measurable (hT : T.FiniteHorizon) {U : Set (X)}
    (hu : MeasurableSet U) (j : ℕ × Bool) :
    MeasurableSet (movedEarly T α k j U) :=
  (flightBad_meas hT _).inter (hu.preimage (undo_meas _ _ _))

/-- Each summand tests failure at the new origin and membership of the
original point in U after reversing the change of origin. -/
theorem early_sum (hT : T.FiniteHorizon) {U : Set (X)}
    (hm : MeasurableSet U) (hp : IsPeriodic U) (N : ℕ) :
    (m).real (U ∩ earlyBad T α k N) ≤
      ∑ j ∈ signedIndices N, (m).real (movedEarly T α k j U) := by
  have := Table.isProbabilityMeasure_muFlat (offset_separation hT) (offset_lt hT) hT
  let A := fun j : ℕ × Bool => U ∩ readFlight T j.2 j.1 ⁻¹' flightBad T (k*scale α j.1)
  have hs : U ∩ earlyBad T α k N ⊆ ⋃ j ∈ signedIndices N, A j := by
    rintro x ⟨hu,hx⟩
    obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp hx
    rcases he with hx|hx
    · exact mem_iUnion₂.mpr ⟨(i,false),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,hu,hx⟩
    · exact mem_iUnion₂.mpr ⟨(i,true),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,hu,hx⟩
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le (signedIndices N) A).trans_eq
    (Finset.sum_congr rfl ?_))
  intro j _
  exact congrArg ENNReal.toReal (read_intersection hT _ _ _ hm hp)

end Flows.Billiards3D.Section.Polygon
end
