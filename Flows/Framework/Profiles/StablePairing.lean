module

public import Flows.Framework.Profiles.EntryBounds

/-! # Stable observations on the joint measure -/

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

variable {y : X × (ℕ → ι) → Y}

/-- Stable observation integrand.
Allow the past of the stable origin to be fixed or obtained
by projecting the symbolic past. -/
def stablePair (T : YoungStructure ψ X Y ι) (v : X → ℝ → ℝ)
    (y : X × (ℕ → ι) → Y) (t : ℝ) (g : M → ℝ) (z : (X × (ℕ → ι)) × ℝ) :=
  v z.1.1 z.2 * g (ψ.act (t+z.2) (T.b (z.1.1,y z.1)))

/-- Lifting a stable profile.
The future marginal and Lebesgue measure are preserved by
forgetting the symbolic past. -/
theorem stable_lift (hi : Integrable (uncurry v) (T.ν.prod volume)) :
    Integrable (fun z : (X × (ℕ → ι)) × ℝ => v z.1.1 z.2) (V.E.m.prod volume) := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have hp : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  have he := hp.skew_product (μc := (volume : Measure ℝ)) (g := fun _ s => s)
    measurable_snd (Eventually.of_forall fun _ => Measure.map_id)
  exact he.integrable_comp_of_integrable hi

/-- Absolute integrability of the stable observation.
Bound the test at every signed time before integration. -/
theorem stable_pair_integrable (hi : Integrable (uncurry v) (T.ν.prod volume))
    (hy : Measurable y) (t : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ L) :
    Integrable (stablePair T v y t g) (V.E.m.prod volume) := by
  have hm : Measurable (fun z : (X × (ℕ → ι)) × ℝ =>
      g (ψ.act (t+z.2) (T.b (z.1.1,y z.1)))) :=
    hg.comp (ψ.measurable.comp ((measurable_const.add measurable_snd).prodMk
      (T.stable_origin.comp ((measurable_fst.comp measurable_fst).prodMk
        (hy.comp measurable_fst)))))
  have hf := V.stable_lift hi
  refine (hf.abs.mul_const L).mono' (hf.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [stablePair,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

/-- Fixed past.
For a fixed past the joint integral reduces to the observation
on a single plaque by the future marginal identity. -/
theorem fixed_pair (u : Profile X Y) (t : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ L) :
    (∫ z, stablePair T u.value (fun _ => u.past) t g z ∂V.E.m.prod volume) =
      u.observe ψ T.b T.ν t g := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  rw [integral_prod _ (V.stable_pair_integrable (profile_integrable T.mass u)
    measurable_const t hg hb)]
  have hp : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  have hi := (u.integrable_contribution ψ T.stable_origin T.mass t hg hb).2
  have he := integral_map hp.measurable.aemeasurable
    (hi.aestronglyMeasurable.mono_measure hp.map_eq.le)
  rw [hp.map_eq] at he
  exact he.symm

end
end Flows.Framework.YoungStructure.Realization
