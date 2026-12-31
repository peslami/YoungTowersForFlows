module

public import Flows.Framework.Recovery.RecoveredPlaque

/-! # Observations of recovered height factors -/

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

/-- Observation at one symbolic past.
Integrate in height at each fixed future and then against the
normalized future measure. The density is inside the integral. -/
def atPast (y : (ℕ → ι)) (f : ℝ → ℝ) (t : ℝ) (g : M → ℝ) :=
  ∫ x, ∫ s, V.E.H x y * f s * g (ψ.act (t+s) (T.u (x,V.π y))) ∂volume ∂T.ν

/-- Observation identity.
The product representation determines the observation for
every time and test simultaneously. -/
theorem recovered_observe (y : (ℕ → ι)) (hf : HeightFactor f) (t : ℝ) (g : M → ℝ) :
    (V.recovered y f).observe ψ T.u T.ν t g = V.atPast y f t g := by
  obtain ⟨hp,he⟩ := V.recovered_eq y hf
  simp only [Profile.observe,hp,he,atPast]

/-- Joint height integrand.
Use the product of the two marginals and Lebesgue measure.
The density is included in the integrand. -/
def pastKernel (F : (ℕ → ι) → ℝ → ℝ) (t : ℝ) (g : M → ℝ) (z : ((ℕ → ι) × X) × ℝ) :=
  V.E.H z.1.2 z.1.1 * F z.1.1 z.2 * g (ψ.act (t+z.2) (T.u (z.1.2,V.π z.1.1)))

/-- Joint measurability.
Compose the coded origin and elapsed time with the flow. -/
theorem measurable_pastKernel (hm : Measurable (uncurry F)) (t : ℝ) (hg : Measurable g) :
    Measurable (V.pastKernel F t g) := by
    have hx := (measurable_snd.comp measurable_fst :
      Measurable (fun z : ((ℕ → ι) × X) × ℝ => z.1.2))
    have hy := (measurable_fst.comp measurable_fst :
      Measurable (fun z : ((ℕ → ι) × X) × ℝ => z.1.1))
    exact ((V.E.measurable.comp (hx.prodMk hy)).mul (hm.comp (hy.prodMk measurable_snd))).mul
      (hg.comp (ψ.measurable.comp ((measurable_const.add measurable_snd).prodMk
        (T.unstable_origin.comp (hx.prodMk (V.measurable.comp hy))))))

/-- Measurability in the symbolic past.
Use the joint measurable integrand before either integration. -/
theorem measurable_atPast (hm : Measurable (uncurry F)) (t : ℝ) (hg : Measurable g) :
    Measurable fun y => V.atPast y (F y) t g := by
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  have he := V.measurable_pastKernel hm t hg
  have hi : StronglyMeasurable (fun p : (ℕ → ι) × X =>
      ∫ s, V.E.H p.2 p.1 * F p.1 s * g (ψ.act (t+s) (T.u (p.2,V.π p.1)))) :=
    he.stronglyMeasurable.integral_prod_right'
  exact (hi.integral_prod_right' (ν := T.ν)).measurable

/-- Linear height cost.
Take the height norm bound from above to include the zero case.
No regularity of the test beyond bounded measurability is used. -/
theorem atPast_bound (y : (ℕ → ι)) (hm : Measurable f) (hi : MemLp f 2 volume)
    (hr : 1 ≤ R) (hs : ∀ s, R ≤ |s| → f s = 0)
    (hk : 0 < K) (he : ∀ x y, |V.E.H x y| ≤ K)
    (t : ℝ) (hg : Measurable g) (hb : ∀ x, |g x| ≤ L) :
    |V.atPast y f t g| ≤ (1+2*R)*(K*heightSize f)*|L| := by
  have hf : HeightFactor f := ⟨hm,hi,R,hr,hs⟩
  rw [← V.recovered_observe y hf,heightSize_eq hi]
  have hw := (V.recovered_eq y hf).2
  let D := K*‖hi.toLp f‖
  have ht : Tendsto (fun B : ℝ => (1+2*R)*B*|L|) (𝓝[>] D) (𝓝 ((1+2*R)*D*|L|)) :=
    ((continuous_const.mul continuous_id).mul continuous_const).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with B hB
  have hd : D < B := hB
  refine ((V.recovered y f).observation_bound ψ T.unstable_origin T.mass t hg hb
    (lt_of_le_of_lt (by unfold D; positivity : 0 ≤ D) hd) hr
    (fun x s h => by rw [hw,hs s h,mul_zero]) (fun x => ?_)).2
  rw [show (V.recovered y f).value x = fun s => V.E.H x y * f s from funext (hw x)]
  exact (height_of_memLp hi).scale
    ((mul_le_mul_of_nonneg_right (he x y) (norm_nonneg _)).trans hd.le)

end
end Flows.Framework.YoungStructure.Realization
