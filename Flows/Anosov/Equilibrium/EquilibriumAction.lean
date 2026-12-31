module

public import Flows.Anosov.Visits.VisitsInvariant
public import Flows.Anosov.Equilibrium.Variational
public import Mathlib.Dynamics.Flow
public import Mathlib.Dynamics.Ergodic.Action.Basic

/-! # Equilibrium, pressure and the invariant sets of the flow -/

@[expose] public section
open Set Filter MeasureTheory Flows.Framework
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- For Theorem B. Continuous flow. The continuous real flow with exactly the original time parameter. -/
def asContinuousFlow : _root_.Flow ℝ M where
  toFun := A.act
  cont' := A.joint
  map_add' s t x := (A.add s t x).symm
  map_zero' := A.zero

/-- For Theorem B. Time maps. -/
@[simp] theorem asContinuousFlow_apply (t : ℝ) (x : M) :
    A.asContinuousFlow t x = A.act t x := rfl

variable [MeasurableSpace M] {μ : Measure M}

/-- For Theorem B. The two ergodicity conventions.
An invariant measure admits either formulation, including
time-dependent null exceptions in the preimage relation. -/
theorem ergodic_action (hi : ∀ t, MeasurePreserving (A.asContinuousFlow t) μ μ) :
    @ErgodicVAdd ℝ M A.asContinuousFlow.toAddAction.toVAdd _ μ ↔ Visits.Ergodic A μ := by
  let : VAdd ℝ M := A.asContinuousFlow.toAddAction.toVAdd
  constructor
  · intro he s hs h
    have : ErgodicVAdd ℝ M μ := he
    have h' (t : ℝ) : (t +ᵥ ·) ⁻¹' s =ᵐ[μ] s :=
      eventuallyEqSet_iff.mpr (h t)
    have hd := aeconst_of_forall_preimage_vadd_ae_eq ℝ hs h'
    change μ s = 0 ∨ μ {x | x ∉ s} = 0
    simpa [eventuallyEmptyOrUniv_iff,ae_iff,or_comm] using hd
  intro he
  have : VAddInvariantMeasure ℝ M μ := ⟨fun t _ hs => (hi t).measure_preimage hs.nullMeasurableSet⟩
  refine ⟨?_⟩
  intro s hs h
  have h' (t : ℝ) : ∀ᵐ x ∂μ, A.act t x ∈ s ↔ x ∈ s :=
    eventuallyEqSet_iff.mp (h t)
  have hd : μ s = 0 ∨ μ {x | x ∉ s} = 0 := he s hs.nullMeasurableSet h'
  simpa [eventuallyEmptyOrUniv_iff,ae_iff,or_comm] using hd

/-- For Theorem B. Attainment of pressure. Use the same real
action, time-one entropy and potential in the variational formula. -/
theorem equilibrium_iff_pressure {φ : M → ℝ}
    (hφ : ∃ α K : ℝ, 0 < α ∧ α ≤ 1 ∧ HolderControl φ α K) :
    A.Equilibrium φ μ ↔ A.Invariant μ ∧ A.energy φ μ = A.pressure φ := by
  constructor
  · rintro ⟨_,hi,hm⟩
    exact ⟨hi,le_antisymm (le_iSup₂_of_le μ hi le_rfl)
      (iSup₂_le fun ν hv => hm ν hv)⟩
  rintro ⟨hi,he⟩
  refine ⟨hφ,hi,fun ν hv => ?_⟩
  rw [he]
  exact le_iSup₂_of_le ν hv le_rfl

end Flows.Anosov.Flow
