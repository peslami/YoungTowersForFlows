module

public import Flows.Framework.Cancellation.ShortError
public import Flows.Framework.Cancellation.ShortCombine
public import Flows.Framework.Replacement.StableReplacement

/-! # Replacement of the positive indices -/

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
variable {r A : ℝ}

variable {Z : Set X} {γ₁ b β α : ℝ}

/-- Lemma 6.7 (Profile after cancellation for real inputs).
The return count precedes the choice of unit amplitude.
At this count both the readiness bounds and the observation
comparison hold with constants uniform over positive indices. -/
theorem short_replacement (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H D c γ₁ b β α)
    (ht : T.ExponentialTail) (hw : w.Reference) (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    ∃ a K δ Q₀ : ℝ, 0 < a ∧ 0 < K ∧ 0 < δ ∧ ∀ Q ≥ Q₀, AdmissibleScale Q →
      ∀ j : ℕ, 1 ≤ j → let q := Q+j*Real.log 2
      ∃ n : ℕ, 1 ≤ n ∧ (n:ℝ) ≤ K*q ∧ ∀ u : Profile X Y, u.Amplitude γ 1 →
        let U := V.stableTransfer n (T.entry u w Q j)
        V.StableBounds a K γ q U ∧
        (∫ p, heightSize (V.atUnstable U p) ∂V.E.m) ≤ K*Real.exp (-δ*q) ∧
        V.Compares u w Q j 0 K δ q U := by
  obtain ⟨a,L,d,Q₀,ha,hL,hd,hr⟩ := V.short_ready H hD ht hw hg hz
  obtain ⟨C,c₁,hC,hc₁,hv⟩ := V.change_to_stable ht hw
  obtain ⟨B,c₂,hB,hc₂,he⟩ := V.short_error ht (zero_le_one.trans hC) hL.le
  obtain ⟨K,e,hK,he₀,hu⟩ := short_combine (zero_lt_one.trans_le hC) hB hc₁ hc₂
  refine ⟨a,max L K,min d e,Q₀,ha,hL.trans_le (le_max_left _ _),lt_min hd he₀,?_⟩
  intro Q hQ hA j hj q
  have hp : 0 ≤ Q := by linarith [hA.1]
  have hq : 0 ≤ q := by unfold q; positivity
  obtain ⟨n,hn,hn',hs⟩ := hr Q hQ hA j hj
  refine ⟨n,hn,hn'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq),?_⟩
  intro u h U
  obtain ⟨hf,_,hm⟩ := hs u h
  refine ⟨hf.enlarge hL.le (le_max_left _ _) hq le_rfl le_rfl,hm.trans ?_,?_⟩
  · exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hq))
      (Real.exp_pos _).le (hL.le.trans (le_max_left _ _))
  intro g hLip t htime
  obtain ⟨hi,hobs⟩ := hv γ hg hz u h Q hp j
  rw [sub_zero]
  exact (hu q t _ _ _ hq htime (hobs g hLip t) (he q hq n hn' hi g hLip t)).trans
    (replacement_le hK.le (le_max_right _ _) hq le_rfl (min_le_right _ _) htime)

/-- Positive indices in the replacement proposition.
Use the transferred entry at the common return count. -/
theorem short_input (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H D c γ₁ b β α)
    (ht : T.ExponentialTail) (hw : w.Reference) (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    V.ShortInput w γ := by
  obtain ⟨a,K,δ,Q₀,ha,hK,hδ,hr⟩ := V.short_replacement H hD ht hw hg hz
  refine ⟨a,K,δ,Q₀,ha,hK,hδ,?_⟩
  intro Q hQ hA j hj u hu q
  obtain ⟨n,_,_,hn⟩ := hr Q hQ hA j hj
  exact ⟨V.stableTransfer n (T.entry u w Q j),hn u hu⟩

/-- Reduction to the initial index.
The positive-index bound leaves the common delay at index
zero as the only remaining input to the replacement argument. -/
theorem centered_of_delayed (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H D c γ₁ b β α)
    (ht : T.ExponentialTail) (hw : w.Reference)
    (h : ∀ γ : ℝ, 0 < γ → γ < T.ζ/2 → V.DelayedInput w γ) :
    T.CenteredDecay := by
  apply V.centered_of_cases ht hw
  intro γ hg hz
  exact ⟨V.short_input H hD ht hw hg (by linarith),h γ hg hz⟩

end
end Flows.Framework.YoungStructure.Realization
