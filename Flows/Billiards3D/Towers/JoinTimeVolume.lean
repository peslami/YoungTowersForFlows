import Flows.Billiards3D.Towers.JoinFlightVolume
import Flows.Billiards3D.Towers.JoinNoVisit
import Flows.Billiards3D.Towers.JoinKac

/-! # The time integral through one return to the block -/

open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Block
open Motion Volume

variable {T : Table} {hT : T.FiniteHorizon} (A : Block (periodic hT))
    {a c K : ℝ} {f : Phase T → ℝ≥0∞}

/-- Q4 implies exhaustion by the iterated preimages of the block. -/
theorem avoids_zero (h₄ : A.Q4 a c K) (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun n => flat (periodic hT) (Visit.avoids (nextPoint hT) A.Q n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => K * exp (-c*n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul K
  have he := (ENNReal.continuous_ofReal.tendsto _).comp ht
  rw [ENNReal.ofReal_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact A.misses_flat h₄ ha n hn

/-- One unshifted return, averaged over the normalized block. -/
theorem elapsed_volume (D : Control T) (h₄ : A.Q4 a c K) (ha : 0 < a) (hc : 0 < c)
    (hf : Measurable f) (hf' : ∀ p, f p ≤ 1) :
    (∫⁻ p, sweep hT f (A.point p) ((A.orbitAt p).elapsed (A.hit (nextPoint hT) p)) ∂A.mass) =
      (flat (periodic hT) A.Q)⁻¹ * ENNReal.ofReal (meanTime T) * (∫⁻ p, f p ∂vol hT) := by
  have : IsFiniteMeasure (flat (periodic hT)) :=
    ⟨by rw [flat_one hT]; exact ENNReal.one_lt_top⟩
  let g := fun x => ∑ n ∈ Finset.range (Visit.first (nextPoint hT) A.Q x),
    flightIntegral hT f ((nextPoint hT)^[n] x)
  have he : (∫⁻ x in A.Q, g x ∂flat (periodic hT)) =
      ∫⁻ x, flightIntegral hT f x ∂flat (periodic hT) :=
    Visit.occupation (periodicSteps hT).next_mass A.measurable (flightIntegral_meas hT hf)
      (flightIntegral_bound hT D hf hf') ENNReal.ofReal_ne_top (A.avoids_zero h₄ ha hc)
  have hh := A.embedded.lintegral_map (μ := A.mass) g
  rw [A.mass_map,lintegral_smul_measure,smul_eq_mul,he,flightIntegral_volume hT hf] at hh
  rw [mul_assoc,hh]
  exact lintegral_congr fun p => A.sweep_elapsed hT hf p _

end Flows.Billiards3D.Section.Block
