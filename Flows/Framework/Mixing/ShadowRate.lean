module

public import Flows.Framework.Mixing.Main

/-! # Decay for densities regular along unstable plaques

The density representation is available up to half the
structural exponent. Decrease the exponent before applying
the uniform plaque estimate. -/

@[expose] public section
open MeasureTheory Set Function Real
open scoped ENNReal
noncomputable section
namespace Flows.Framework.YoungStructure.Realization
universe v
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y : Type*} {ι : Type v} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
variable {Z : Set X} {C c γ D β α₀ : ℝ}
variable {f : M → ℝ} {K α ξ : ℝ}

/-- Decreasing the unstable exponent.
Both the future distance and the height increment are at
most one in the two defining bounds. -/
theorem UnstableRegular.weaken {V : T.Realization} (h : V.UnstableRegular f K α)
    (hx : 0 < ξ) (ha : ξ ≤ α) : V.UnstableRegular f K ξ := by
  have he {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : K^2 * s ^ (2*α) ≤ K^2 * s ^ (2*ξ) :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge_of_imp hs hs'
      (by linarith) (fun _ h' => by linarith)) (sq_nonneg _)
  refine ⟨h.measurable,h.bound,?_⟩
  filter_upwards [h.estimates] with y hy
  intro x z I hi hn hl
  obtain ⟨h₁,h₂⟩ := hy x z I hi hn hl
  exact ⟨h₁.trans (he dist_nonneg (T.distortion.diameter _ _)),
    fun b hb => (h₂ b hb).trans (he (abs_nonneg _) hb)⟩

/-- Corollary 10.3 (Decay for unstable regular densities).
The two constants precede the density, its size and the
Lipschitz test. The time in the correlation is nonnegative. -/
theorem unstable_rate (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H C c γ D β α₀)
    (ht : T.ExponentialTail) (ha : 0 < α) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧
      ∀ {f : M → ℝ} {K : ℝ}, V.UnstableRegular f K α →
      ∀ {g : M → ℝ} {L : ℝ}, HolderControl g 1 L → ∀ t : ℝ, 0 ≤ t →
        ‖correlation ψ V.phaseMeasure f g t‖ ≤ P * K * L * exp (-d*t) := by
  let _ := V.finite_labels ht
  let ξ := min α (T.ζ/2)
  have hx : 0 < ξ := lt_min ha (half_pos T.distortion.exponent)
  have hx' : ξ ≤ T.ζ/2 := min_le_right _ _
  obtain ⟨A,b,J,hA,hb,hJ,hu⟩ := V.unstable_representations ht hx hx'
  obtain ⟨P,d,hP,hd,hp⟩ := V.plaque_decay H hD ht hx (by linarith [T.exponent])
    (show (1 : ℝ) ≤ 2 by norm_num)
  refine ⟨max P 10 * A * J,min d b,by positivity,lt_min hd hb,?_⟩
  intro f K hf g L hg t htime
  obtain ⟨p,_⟩ := nonempty_of_measure_ne_zero (V.phase_invariant.1.trans_ne one_ne_zero)
  have hk := (abs_nonneg _).trans (hf.bound p)
  rcases hk.eq_or_lt with he | hk
  · subst K
    have hz : f = fun _ => 0 := funext fun z => abs_nonpos_iff.mp (hf.bound z)
    simp [hz,correlation]
  obtain ⟨U,hU⟩ := hu f K hk (hf.weaken hx (min_le_left _ _))
  refine (hU.estimate hp V.phase_invariant.1 (mul_pos hA hk) (by norm_num)
    (lt_min hd hb) (min_le_left _ _) (min_le_right _ _) hg htime).trans_eq ?_
  norm_num
  ring

end Flows.Framework.YoungStructure.Realization
