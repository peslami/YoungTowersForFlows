import Flows.Billiards3D.Towers.YoungCoordinates
import Flows.Billiards3D.Towers.JoinTimeVolume

/-! # Exponential integrability of the signed stable clock -/

open Set Billiard3D MeasureTheory Real Filter Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Block
open Motion
variable {T : Table} {hT : T.FiniteHorizon} {A : Block (periodic hT)}
    {γ L b B a c K : ℝ} {k : ℕ}

/-- A long signed clock forces many missed visits.
The two endpoint offsets cost at most twice their common bound. -/
theorem long_clock (D : Control T) (h₂ : A.Q2 γ L) (h₃ : A.Spaced k)
    (h₈ : A.Q8 (flow hT) b B) (v : A.J) (n : ℕ) :
    ∀ᵐ p ∂A.mass, 2*B+D.L*n < |A.futureTime (periodicSteps hT) v p.1| →
      ∀ j < n, (A.orbitAt p).point (periodic hT) ((j:ℤ)+1) ∉ A.Q := by
  let R := periodicSteps hT
  filter_upwards [A.hit_positive hT R.next_mass] with p hp ht j hj
  let m := A.hit R.next p
  let q := A.revisit R.next p
  have he := A.futureTime_eq R hT h₂ h₃ v p hp
  have hu := (h₈ q.1 v q.2).1
  have hv := (h₈ p.1 v p.2).1
  have hs : n < m := by
    by_contra! hm
    have hb := ((A.orbitAt p).elapsed_bounds D m).2.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) D.upper_pos.le)
    apply ht.not_ge
    rw [he,stableGap]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (show |(A.orbitAt p).elapsed m| ≤ n*D.L from ?_) hu)) hv).trans_eq ?_)
    · rw [abs_of_nonneg ((A.orbitAt p).elapsed_nonneg m)]
      exact hb
    ring
  have hh := ((Visit.first_eq (f := R.next) (E := A.Q) (x := A.point p) hp).mp rfl).2 (j+1) (by omega) (show j+1 < m by omega)
  rw [A.from_point R] at hh
  simpa only [Nat.cast_add,Nat.cast_one] using hh

/-- Exponential integral on the original future marginal. -/
theorem clock_tail (D : Control T) (h₂ : A.Q2 γ L) (h₃ : A.Spaced k)
    (h₄ : A.Q4 a c K) (ha : 0 < a) (hc : 0 < c) (hK : 1 ≤ K)
    (h₈ : A.Q8 (flow hT) b B) (v : A.J) (u : A.I) :
    ∃ r > 0, Integrable (fun x => exp (r*|A.futureTime (periodicSteps hT) v x|)) A.first := by
  have hm := (A.times_meas (periodicSteps hT) (periodic_lengths hT A) v u 0).1.abs
  have : IsFiniteMeasure A.mass :=
    ⟨by rw [A.mass_one (flat_one hT _)]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure A.first := by unfold first; infer_instance
  let F := (flat (periodic hT) A.Q)⁻¹
  have hf : F ≠ ∞ := ENNReal.inv_ne_top.mpr A.positive.ne'
  refine roof_integral (A := 2*B) (B := F.toReal*K) hm D.upper_pos hc ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have he := (measure_mono_ae (s := {p | 2*B+D.L*n < |A.futureTime (periodicSteps hT) v p.1|})
    (μ := A.mass) (t := {p | ∀ j < n, (A.orbitAt p).point (periodic hT) ((j:ℤ)+1) ∉ A.Q})
    (long_clock D h₂ h₃ h₈ v n)).trans (A.misses_mass h₄ ha n hn)
  have hp := mul_pos (zero_lt_one.trans_le hK) (exp_pos (-c*n))
  rw [measureReal_def,first,Measure.map_apply measurable_fst (measurableSet_lt measurable_const hm)]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top) he).trans_eq ?_
  unfold F
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le,mul_assoc]

/-- Both integrals on the support. -/
theorem supported_tail [MetricSpace A.I] [BorelSpace A.I] [SecondCountableTopology A.I]
    (D : Control T) (h₂ : A.Q2 γ L) (h₃ : A.Spaced k) (h₄ : A.Q4 a c K)
    (ha : 0 < a) (hc : 0 < c) (hK : 1 ≤ K) (h₈ : A.Q8 (flow hT) b B) (v : A.J) (u : A.I) :
    let τ := fun x : A.first.support => A.futureTime (periodicSteps hT) v x.val
    Integrable τ (Support.core A.first) ∧
      ∃ r > 0, Integrable (fun x => exp (r*τ x)) (Support.core A.first) := by
  obtain ⟨r,hr,hi⟩ := clock_tail D h₂ h₃ h₄ ha hc hK h₈ v u
  have hm := (A.times_meas (periodicSteps hT) (periodic_lengths hT A) v u 0).1.comp
    (measurable_subtype_coe (p := fun x => x ∈ A.first.support))
  have hj := (Support.inclusion A.first).integrable_comp_of_integrable hi
  intro τ
  refine ⟨(hj.const_mul r⁻¹).mono' hm.aestronglyMeasurable ?_,
    r,hr,hj.mono' (measurable_const.mul hm).exp.aestronglyMeasurable ?_⟩
  · apply ae_of_all
    intro x
    change ‖τ x‖ ≤ r⁻¹ * exp (r*|τ x|)
    rw [Real.norm_eq_abs,le_inv_mul_iff₀ hr]
    exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  apply ae_of_all
  intro x
  change ‖exp (r*τ x)‖ ≤ exp (r*|τ x|)
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) hr.le)

end Flows.Billiards3D.Section.Block
