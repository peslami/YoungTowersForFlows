import Flows.Billiards3D.Towers.YoungDuration

/-! # Cancellation of the stable endpoint corrections -/

open Set Billiard3D MeasureTheory Real Filter Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Block
open Motion
variable {T : Table} {hT : T.FiniteHorizon} {A : Block (periodic hT)}
    {γ L b B a c K : ℝ} {k : ℕ}
open Volume

/-- Segment identity at a returning point.
The shifted time may be negative. Both decompositions end at the
stable origin associated to the next return. -/
theorem endpoint_correction (h₂ : A.Q2 γ L) (h₃ : A.Spaced k) (v : A.J)
    {g : Phase T → ℝ} (hg : Measurable g) (hb : ∀ p, |g p| ≤ 1)
    (p : A.I × A.J) (hp : 1 ≤ A.hit (periodicSteps hT).next p) :
    let q := A.revisit (periodicSteps hT).next p
    let φ := fun w : A.I × A.J => A.a w.1 v w.2
    (flow hT).segment g (A.stable v p.1 p.2) (A.futureTime (periodicSteps hT) v p.1) =
      (flow hT).segment g (A.point p) (A.duration p) +
      (flow hT).segment g (A.point q) (φ q) - (flow hT).segment g (A.point p) (φ p) := by
  intro q φ
  have he : φ p + A.futureTime (periodicSteps hT) v p.1 = A.duration p + φ q := by
    rw [A.futureTime_eq (periodicSteps hT) hT h₂ h₃ v p hp,stableGap,add_sub_cancel]
    rfl
  have hs : (flow hT).act (A.duration p) (A.point p) = A.point q := by
    have h := (A.orbitAt p).section_arrival hT (A.hit (periodicSteps hT).next p)
    rw [A.orbit_point,← A.next_return] at h
    exact h
  have hw := congrArg ((flow hT).segment g (A.point p)) he
  rw [(flow hT).segment_add hg hb,(flow hT).segment_add hg hb,hs] at hw
  change (flow hT).segment g ((flow hT).act (φ p) (A.point p)) _ = _
  linarith only [hw]

/-- Cancellation on the original block.
Both endpoint integrals use the normalized restriction to the rectangle. -/
theorem integral_shift (D : Control T) (h₂ : A.Q2 γ L) (h₃ : A.Spaced k)
    (h₄ : A.Q4 a c K) (ha : 0 < a) (hc : 0 < c) (h₈ : A.Q8 (flow hT) b B)
    (u : A.I) (v : A.J) {g : Phase T → ℝ} (hg : Measurable g) (hb : ∀ p, |g p| ≤ 1) :
    (∫ p, (flow hT).segment g (A.stable v p.1 p.2) (A.futureTime (periodicSteps hT) v p.1)
      ∂A.mass) = ∫ p, (flow hT).segment g (A.point p) (A.duration p) ∂A.mass := by
  have : IsFiniteMeasure A.mass :=
    ⟨by rw [A.mass_one (flat_one hT _)]; exact ENNReal.one_lt_top⟩
  have hs : Integrable (fun p : A.I × A.J => A.a p.1 v p.2) A.mass := Integrable.of_bound
    (A.offsets_meas (periodic_lengths hT A) v u 0).1.aestronglyMeasurable B
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact (h₈ p.1 v p.2).1)
  have hn := (periodicSteps hT).next_mass
  refine Eq.trans (integral_congr_ae ?_) (integral_correction (A.revisit_preserves hT hn)
    ((flow hT).integrable_segment hg hb A.embedded.measurable (duration_integrable D h₄ ha hc))
    ((flow hT).integrable_segment hg hb A.embedded.measurable hs))
  filter_upwards [A.hit_positive hT hn] with p hp
  exact endpoint_correction h₂ h₃ v hg hb p hp

/-- Signed rectangle formula on the supported product.
For nonnegative tests bounded by one the integral is the phase integral
multiplied by the ratio of mean flight time to section mass. -/
theorem signed_volume [MetricSpace A.I] [BorelSpace A.I] [SecondCountableTopology A.I]
    {H : A.I × A.J → ℝ} (D : Control T) (h₁ : A.Q1 H K) (h₂ : A.Q2 γ L) (h₃ : A.Spaced k)
    (h₄ : A.Q4 a c K) (ha : 0 < a) (hc : 0 < c) (h₈ : A.Q8 (flow hT) b B)
    (u : A.I) (v : A.J) {g : Phase T → ℝ} (hg : Measurable g)
    (hp : ∀ p, 0 ≤ g p) (hb : ∀ p, |g p| ≤ 1) :
    (∫ p, (flow hT).segment g (A.base v p) (A.futureTime (periodicSteps hT) v p.1.val)
      ∂A.retained H) =
      ((flat (periodic hT) A.Q)⁻¹ * ENNReal.ofReal (meanTime T)).toReal * ∫ x, g x ∂vol hT := by
  rw [← duration_volume D h₄ ha hc hg hp hb,← integral_shift D h₂ h₃ h₄ ha hc h₈ u v hg hb]
  exact (A.include_mass h₁).integral_comp A.include_meas
    (fun p => (flow hT).segment g (A.stable v p.1 p.2) (A.futureTime (periodicSteps hT) v p.1))

end Flows.Billiards3D.Section.Block
