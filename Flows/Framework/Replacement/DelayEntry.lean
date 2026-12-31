module

public import Flows.Framework.Replacement.DelayUniform
public import Flows.Framework.Profiles.EntryBounds
public import Flows.Framework.Profiles.EntryPointwise

/-! # A common delay at index zero

At fixed initial scale use all unit amplitudes as the index set.
The subtraction of the reference profile centers every initial
tower input before choosing the delay. -/

@[expose] public section
open MeasureTheory Function Real
open scoped ENNReal
noncomputable section
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
variable {w : Profile X Y} {χ : ℝ → ℝ} {K γ Q : ℝ}

/-- Centering on the tower.
The mean roof in the tower input cancels the normalization
of the tower measure, leaving the centered product integral. -/
theorem towerInput_entry_mass (hw : w.Reference) (u : Profile X Y) (Q : ℝ) (j : ℕ) :
    (∫ z, V.towerInput (T.entry u w Q j) z ∂V.towerMeasure) = 0 := by
  let _ : IsFiniteMeasure T.ν := ⟨T.mass.trans_lt ENNReal.one_lt_top⟩
  have hi := T.entry_integrable u w Q j
  rw [V.towerInput_mass (T.measurable_entry u w Q j) hi]
  exact (integral_prod _ hi).symm.trans (T.entry_mass u hw Q j)

/-- Uniform initial bounds at index zero.
The support radius is fixed. The inverse square of the
initial width supplies the factor exponential in twice the
initial scale parameter. -/
theorem delay_entry (hw : w.Reference) :
    ∃ L B : ℝ, 1 ≤ L ∧ 0 < B ∧ ∀ γ : ℝ, 0 < γ → γ ≤ T.ζ →
      ∀ Q : ℝ, 0 ≤ Q → ∀ u : Profile X Y, u.Amplitude γ 1 →
        Measurable (uncurry (T.entry u w Q 0)) ∧
        (∀ x s, T.entry u w Q 0 x s ≠ 0 → |s| ≤ L) ∧
        PointwiseRegular (T.entry u w Q 0) γ (B*exp (2*Q)) ∧
        (∫ z, V.towerInput (T.entry u w Q 0) z ∂V.towerMeasure) = 0 := by
  obtain ⟨L,_,hL,_,hs⟩ := T.entry_bounds w
  obtain ⟨B,hB,hp⟩ := T.entry_pointwise hw
  refine ⟨L,B,hL,hB,?_⟩
  intro γ hg hz Q hq u hu
  refine ⟨T.measurable_entry u w Q 0,
    fun x s h => le_of_not_ge (fun he => h ((hs Q hq γ u hu 0).1 x s he)),?_,
    V.towerInput_entry_mass hw u Q 0⟩
  have he : B / dyadicWidth Q 0 ^ 2 = B * exp (2*Q) := by
    rw [dyadicWidth,pow_zero,one_mul,exp_neg,inv_pow,div_inv_eq_mul,two_mul,exp_add,sq]
  rw [← he]
  exact hp γ hg hz u hu Q hq 0

/-- Lemma 7.6 (Common delay at the longest scale).
Choose the delay after specifying the target scale and the
lower bound. The delay works for every unit amplitude. -/
theorem delay_entry_uniform (ht : T.ExponentialTail)
    (he : V.D.flow.EigenConstants V.towerMeasure V.tower_preserves)
    (hχ : Smoothing χ K) (hw : w.Reference) (hg : 0 < γ) (hz : γ ≤ T.ζ)
    (hq : 0 ≤ Q) (D₀ : ℝ) :
    ∀ S ≥ Q, ∃ D ≥ D₀, ∀ u : Profile X Y, u.Amplitude γ 1 →
      Integrable (fun p => uncurry (V.delayedProfile χ (T.entry u w Q 0) D) p ^ 2)
        (T.ν.prod volume) ∧
      (∫ p, uncurry (V.delayedProfile χ (T.entry u w Q 0) D) p ^ 2 ∂T.ν.prod volume) ≤
        exp (-S)^2 := by
  intro S _
  obtain ⟨L,B,_,hB,h⟩ := V.delay_entry hw
  let I := {u : Profile X Y // u.Amplitude γ 1}
  let v := fun i : I => T.entry i.val w Q 0
  have hu (i : I) := h γ hg hz Q hq i.val i.property
  obtain ⟨D,hD,hd⟩ := V.delay_uniform ht he hχ v (mul_nonneg hB.le (exp_pos (2*Q)).le)
    hg hz (fun i => (hu i).1) (fun i => (hu i).2.1) (fun i => (hu i).2.2.1)
    (fun i => (hu i).2.2.2) D₀ (sq_pos_of_pos (exp_pos (-S)))
  refine ⟨D,hD,fun u ha => ?_⟩
  obtain ⟨hi,hs⟩ := hd ⟨u,ha⟩
  exact ⟨hi.integrable_sq,hs⟩

end Flows.Framework.YoungStructure.Realization
