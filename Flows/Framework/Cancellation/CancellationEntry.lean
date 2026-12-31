module

public import Flows.Framework.Cancellation.StableEntryBound

/-! # Uniform entry bounds for cancellation -/

@[expose] public section
namespace Flows.Framework.YoungStructure.Realization
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {w : Profile X Y}

/-- Uniform stable inputs for cancellation.
The support, height and regularity bounds give one constant `C`
for all admissible exponents, amplitudes and indices. These bounds
require no tail estimate for the return time. -/
theorem cancellation_entry (T : YoungStructure ψ X Y ι) (hw : w.Reference) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ T.ζ →
      ∀ u : Profile X Y, u.Amplitude γ 1 → ∀ Q : ℝ, 0 ≤ Q → ∀ j : ℕ,
        EntryEstimates T (T.entry u w Q j) γ C (dyadicWidth Q j) := by
  obtain ⟨R,K,hr,_,hb⟩ := T.entry_bounds w
  obtain ⟨L,_,he⟩ := T.entry_regular hw
  let C := max R (max K L)
  have hR : R ≤ C := le_max_left _ _
  have hK : K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hL : L ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hr.trans hR,?_⟩
  intro γ hg hg' u hu Q hq j
  obtain ⟨hs,hh⟩ := hb Q hq γ u hu j
  obtain ⟨hf,hi,hv⟩ := he γ hg hg' u hu Q hq j
  have hle := div_le_div_of_nonneg_right hL (width_bounds hq j).1.le
  exact ⟨T.measurable_entry u w Q j,fun x s h => hs x s (hR.trans h),
    T.entry_integrable u w Q j,T.entry_mass u hw Q j,fun x => (hh x).mono hK,
    hf,fun x => (hi x).mono hle,fun x z => (hv x z).mono
      (mul_le_mul_of_nonneg_right hle (by positivity))⟩

end
end Flows.Framework.YoungStructure.Realization
