module

public import Flows.Framework.Recovery.RecoveredObservation

/-! # Integration of the recovered observations over pasts -/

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

/-- Observation of a height family.
Use the symbolic past marginal of the natural extension. -/
def pastObservation (F : (ℕ → ι) → ℝ → ℝ) (t : ℝ) (g : M → ℝ) :=
  ∫ y, V.atPast y (F y) t g ∂V.E.m.snd

/-- Integrated product estimate.
The height support is common to the sections. Only the integral
of their height norms appears on the right. -/
theorem past_bound (hm : Measurable (uncurry F)) (hr : 1 ≤ R)
    (hf : ∀ᵐ y ∂V.E.m.snd, MemLp (F y) 2 volume ∧ ∀ s, R ≤ |s| → F y s = 0)
    (hi : Integrable (fun y => heightSize (F y)) V.E.m.snd)
    (hk : 0 < K) (he : ∀ x y, |V.E.H x y| ≤ K)
    (t : ℝ) (hg : Measurable g) (hb : ∀ x, |g x| ≤ L) :
    Integrable (fun y => (V.recovered y (F y)).observe ψ T.u T.ν t g) V.E.m.snd ∧
    (∫ y, (V.recovered y (F y)).observe ψ T.u T.ν t g ∂V.E.m.snd) =
      V.pastObservation F t g ∧
    |V.pastObservation F t g| ≤ (1+2*R)*K*|L| * (∫ y, heightSize (F y) ∂V.E.m.snd) := by
  have hmy (y : ℕ → ι) : Measurable (F y) := hm.comp (measurable_const.prodMk measurable_id)
  have ha : (fun y => (V.recovered y (F y)).observe ψ T.u T.ν t g) =ᵐ[V.E.m.snd]
      fun y => V.atPast y (F y) t g := by
    filter_upwards [hf] with y hy
    exact V.recovered_observe y ⟨hmy y,hy.1,R,hr,hy.2⟩ t g
  let D := (1+2*R)*K*|L|
  have hd : ∀ᵐ y ∂V.E.m.snd, |V.atPast y (F y) t g| ≤ D*heightSize (F y) := by
    filter_upwards [hf] with y hy
    exact (V.atPast_bound y (hmy y) hy.1 hr hy.2 hk he t hg hb).trans_eq (by unfold D; ring)
  have hu := (hi.const_mul D).mono' (V.measurable_atPast hm t hg).aestronglyMeasurable
    (hd.mono fun y hy => by rwa [Real.norm_eq_abs])
  refine ⟨hu.congr ha.symm,integral_congr_ae ha,?_⟩
  unfold pastObservation
  rw [← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hu.abs (hi.const_mul D) hd)

end
end Flows.Framework.YoungStructure.Realization
