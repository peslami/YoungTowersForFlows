module

public import Flows.Framework.Recovery.WeightedFamily
public import Flows.Framework.Plaques.UnstableIntegral

/-! # Observations on the natural extension with a height coordinate -/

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

/-- Joint observation.
The base point carries both the future and symbolic past.
Integrate height against Lebesgue measure at the unstable origin. -/
def jointObservation (U : X × (ℕ → ι) → ℝ → ℝ) (t : ℝ) (g : M → ℝ) :=
  ∫ p, ∫ s, U p s * g (ψ.act (t+s) (T.u (p.1,V.π p.2))) ∂volume ∂V.E.m

/-- Joint integrand.
The phase test is bounded uniformly in the base point and height. -/
theorem joint_integrable (hi : Integrable (uncurry U) (V.E.m.prod volume))
    (t : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ L) :
    Integrable (fun z : (X × (ℕ → ι)) × ℝ =>
      U z.1 z.2 * g (ψ.act (t+z.2) (T.u (z.1.1,V.π z.1.2)))) (V.E.m.prod volume) := by
  have hm : Measurable (fun z : (X × (ℕ → ι)) × ℝ =>
      g (ψ.act (t+z.2) (T.u (z.1.1,V.π z.1.2)))) :=
    hg.comp (ψ.measurable.comp ((measurable_const.add measurable_snd).prodMk
      (T.unstable_origin.comp ((measurable_fst.comp measurable_fst).prodMk
        (V.measurable.comp (measurable_snd.comp measurable_fst))))))
  refine (hi.abs.mul_const L).mono' (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

/-- Difference of observations.
Use the joint integral to subtract two integrable densities. -/
theorem joint_sub (hi : Integrable (uncurry U) (V.E.m.prod volume))
    (hj : Integrable (uncurry W) (V.E.m.prod volume))
    (t : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ L) :
    V.jointObservation (fun p s => U p s - W p s) t g =
      V.jointObservation U t g - V.jointObservation W t g := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have hu := V.joint_integrable hi t hg hb
  have hw := V.joint_integrable hj t hg hb
  unfold jointObservation
  rw [← integral_prod _ hu,← integral_prod _ hw,← integral_sub hu hw]
  exact (by simpa only [Pi.sub_apply,sub_mul] using (integral_prod _ (hu.sub hw)).symm)

/-- Height error in an observation.
A weighted height error at almost every base point gives a
uniform observation error at all signed times. -/
theorem joint_bound (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : X × (ℕ → ι) → ℝ → ℝ) (d : X × (ℕ → ι) → ℝ)
      (K : ℝ), Measurable (uncurry U) → (∀ᵐ p ∂V.E.m, WeightedHeight (U p) a (d p) K) →
      ∀ t g L, Measurable g → (∀ z, |g z| ≤ L) → |V.jointObservation U t g| ≤ C*K*|L| := by
  obtain ⟨C,hc,he⟩ := WeightedHeight.family ha
  refine ⟨C,hc,fun U d K hm hw t g L hg hb => ?_⟩
  have hμ : V.E.m univ = 1 := by rw [← Measure.snd_univ,V.E.mass]
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  obtain ⟨hi,hs⟩ := he hμ U d K hm hw
  have hu := V.joint_integrable hi t hg hb
  unfold jointObservation
  rw [← integral_prod _ hu]
  refine abs_integral_le_integral_abs.trans ((integral_mono hu.abs
    (hi.abs.mul_const |L|) (fun z => ?_)).trans ?_)
  · simp only [abs_mul,uncurry]
    exact mul_le_mul_of_nonneg_left ((hb _).trans (le_abs_self _)) (abs_nonneg _)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)

end
end Flows.Framework.YoungStructure.Realization
