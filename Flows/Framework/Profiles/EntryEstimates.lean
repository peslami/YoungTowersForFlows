module

public import Flows.Framework.Profiles.EntryRegularity

/-! # Change to stable heights for unit amplitudes -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}

/-- Stable input estimates.
Record the estimates needed for the return operators with one
common constant and the width of the current index. -/
structure EntryEstimates (T : YoungStructure ψ X Y ι) (v : X → ℝ → ℝ) (γ C r : ℝ) : Prop where
  measurable : Measurable (uncurry v)
  support : ∀ x s, C ≤ |s| → v x s = 0
  integrable : Integrable (uncurry v) (T.ν.prod volume)
  mass : (∫ p, uncurry v p ∂T.ν.prod volume) = 0
  height : ∀ x, HeightBound (v x) C
  regular : EntryRegular v γ (C/r)

/-- Lemma 5.5 (Change to stable heights).
The constants are uniform over all unit amplitudes, scales,
indices and admissible exponents for a fixed reference. -/
theorem change_to_stable (ht : T.ExponentialTail) (hw : w.Reference) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ ≤ T.ζ →
      ∀ u : Profile X Y, u.Amplitude γ 1 → ∀ Q : ℝ, 0 ≤ Q → ∀ j : ℕ,
        EntryEstimates T (T.entry u w Q j) γ C (dyadicWidth Q j) ∧
        ∀ g, UnitLip g → ∀ t : ℝ,
          |u.centered w ψ T.u T.ν Q j t g - V.stableObservation (T.entry u w Q j) t g| ≤
            C*Real.exp (-c*t) := by
  obtain ⟨R,K,hr,hk,hb⟩ := T.entry_bounds w
  obtain ⟨L,hl,he⟩ := T.entry_regular hw
  obtain ⟨D,c,hd,hc,ha⟩ := V.entry_decay ht w
  let C := R+K+L+D
  have hR : R ≤ C := by unfold C; linarith
  have hK : K ≤ C := by unfold C; linarith
  have hL : L ≤ C := by unfold C; linarith
  have hD : D ≤ C := by unfold C; linarith
  refine ⟨C,c,hr.trans hR,hc,fun γ hg hg' u hu Q hq j => ?_⟩
  obtain ⟨hs,hh⟩ := hb Q hq γ u hu j
  obtain ⟨hf,hi,hv⟩ := he γ hg hg' u hu Q hq j
  have hle := div_le_div_of_nonneg_right hL (width_bounds hq j).1.le
  exact ⟨⟨T.measurable_entry u w Q j,fun x s h => hs x s (hR.trans h),
    T.entry_integrable u w Q j,T.entry_mass u hw Q j,fun x => (hh x).mono hK,
    hf,fun x => (hi x).mono hle,fun x z => (hv x z).mono
      (mul_le_mul_of_nonneg_right hle (by positivity))⟩,
    fun g h t => (ha Q hq γ u hu j g h t).trans
      (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)⟩

end
end Flows.Framework.YoungStructure.Realization
