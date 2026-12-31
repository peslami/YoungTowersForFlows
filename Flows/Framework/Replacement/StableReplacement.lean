module

public import Flows.Framework.Replacement.ReplacementCases

/-! # Replacement and the reduction of centered decay -/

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


/-- Proposition 7.7 (Replacement from the two scale estimates).
Choose the delay once for the zero index. All positive indices
use delay zero. The constants for recovery and comparison are
uniform over both cases and both scales. -/
theorem replacement_of_cases (hw : w.Reference)
    (hs : V.ShortInput w γ) (hl : V.DelayedInput w γ) :
    ∃ a C c : ℝ, 0 < a ∧ 0 < C ∧ 0 < c ∧
      Recovery.Replacement (V.StableReady a C c γ) w ψ T.u T.ν γ := by
  obtain ⟨a,C,c,Q₀,ha,hC,hc,hf⟩ := hs
  obtain ⟨b,L,d,Q₁,D₀,hb,hL,hd,hD,hg⟩ := hl
  let A := max 1 (max C L)
  let e := min 1 (min c d)
  have hA : 1 ≤ A := le_max_left _ _
  have hAC : C ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hAL : L ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have he : 0 < e := lt_min one_pos (lt_min hc hd)
  have hec : e ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hed : e ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  have hp := one_pos.trans_le hA
  refine ⟨min a b,A,e,lt_min ha hb,hp,he,A,e,max Q₀ Q₁,hp,he,?_⟩
  intro Q hQ hq S hS
  have hQ' : 0 ≤ Q := by linarith [hq.1]
  obtain ⟨f,hv,hu⟩ := hg Q ((le_max_right _ _).trans hQ) hq
  obtain ⟨D,hD',hi⟩ := hu S hS
  refine ⟨D,hD.trans hD',?_⟩
  intro j u h
  by_cases hj : j = 0
  · subst j
    simp only [ite_true]
    obtain ⟨hf',he'⟩ := hv D hD' u h
    obtain ⟨ht,ht'⟩ := hi u h
    refine V.replacement_at hw hL hd hAL (min_le_right _ _) hed hQ' hS hf' ?_ he'
    apply (V.stable_size_bound hf'.1 (Real.exp_pos _).le ht ht').trans
    have hle : -S ≤ -e*S := by
      nlinarith [show e ≤ 1 from min_le_left _ _,hQ'.trans hS]
    exact (Real.exp_le_exp.mpr hle).trans (le_mul_of_one_le_left (Real.exp_pos _).le hA)
  simp only [ite_eq_right hj]
  obtain ⟨v,hf',hi',he'⟩ := hf Q ((le_max_left _ _).trans hQ) hq j
    (Nat.one_le_iff_ne_zero.mpr hj) u h
  have hr : 0 ≤ Q + j*Real.log 2 :=
    add_nonneg hQ' (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  refine V.replacement_at hw hC hc hAC (min_le_left _ _) hec hr le_rfl hf' (hi'.trans ?_) he'
  exact mul_le_mul hAC (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg hec) hr)) (Real.exp_pos _).le hp.le

/-- Centered decay from the two replacement cases.
Apply recovery at the same amplitude exponent as replacement.
The reference profile stays fixed across exponents. -/
theorem centered_of_cases (ht : T.ExponentialTail) (hw : w.Reference)
    (h : ∀ γ : ℝ, 0 < γ → γ < T.ζ/2 → V.ShortInput w γ ∧ V.DelayedInput w γ) :
    T.CenteredDecay := by
  apply V.centered_of_recovery hw
  intro γ hg hg'
  obtain ⟨hs,hl⟩ := h γ hg hg'
  obtain ⟨a,C,c,ha,hC,hc,hr⟩ := V.replacement_of_cases hw hs hl
  exact ⟨V.StableReady a C c γ,V.recovery_of_stable ht ha hC hc hg,hr⟩

end
end Flows.Framework.YoungStructure.Realization
