module

public import Flows.Framework.Recovery.HeightTransport
public import ErgodicTheory.NaturalExtension.Projection

/-! # Observations of densities constant along unstable plaques -/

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

/-- Lifting a height family.
Projection to symbolic past and height preserves the product
measure because the past measure is the second marginal. -/
theorem lift_integrable (hi : Integrable (uncurry F) (V.E.m.snd.prod volume)) :
    Integrable (uncurry (fun p : X × (ℕ → ι) => F p.2)) (V.E.m.prod volume) := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have hp : MeasurePreserving Prod.snd V.E.m V.E.m.snd := ⟨measurable_snd,rfl⟩
  have he := hp.skew_product (μc := (volume : Measure ℝ)) (g := fun _ s => s)
    measurable_snd (Eventually.of_forall fun _ => Measure.map_id)
  exact he.integrable_comp_of_integrable hi

/-- Joint and marginal formulas.
Disintegrate the joint observation into the two marginals.
The joint density enters exactly once. -/
theorem joint_past (hi : Integrable (uncurry F) (V.E.m.snd.prod volume))
    (t : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ L) :
    V.jointObservation (fun p => F p.2) t g = V.pastObservation F t g := by
  have hu := V.joint_integrable (V.lift_integrable hi) t hg hb
  unfold jointObservation
  rw [V.integrate_joint hu.integral_prod_left]
  simp only [pastObservation,atPast,mul_assoc,integral_const_mul]

/-- Transport on pasts.
The backward return discards the first symbol and adds the
preceding unstable time to the argument in height. -/
def movePast (F : (ℕ → ι) → ℝ → ℝ) (y : ℕ → ι) (s : ℝ) :=
  F (tail y) (s+V.previousTime y)

/-- Preservation of integrability.
The shift preserves the symbolic past measure and the remaining
translation preserves Lebesgue measure on each height line. -/
theorem move_integrable (hi : Integrable (uncurry F) (V.E.m.snd.prod volume)) :
    Integrable (uncurry (V.movePast F)) (V.E.m.snd.prod volume) := by
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  have he := V.E.shift.skew_product (μc := (volume : Measure ℝ))
    (g := fun y s => s+V.previousTime y)
    (measurable_snd.add (V.measurable_previousTime.comp measurable_fst))
    (Eventually.of_forall fun y => (measurePreserving_add_right volume (V.previousTime y)).map_eq)
  exact he.integrable_comp_of_integrable hi

/-- One return for a plaque mean.
The translated family gives the original observation at the
same time, with no displacement in the observation variable. -/
theorem past_return (hm : Measurable (uncurry F))
    (hi : Integrable (uncurry F) (V.E.m.snd.prod volume))
    (t : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ L) :
    V.pastObservation (V.movePast F) t g = V.pastObservation F t g := by
  rw [← V.joint_past (V.move_integrable hi) t hg hb,← V.joint_past hi t hg hb]
  exact V.joint_return (U := fun p => F p.2)
    (hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) t hg

end
end Flows.Framework.YoungStructure.Realization
