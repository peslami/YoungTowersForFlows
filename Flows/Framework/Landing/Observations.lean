module

public import Flows.Framework.Landing.HeightIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Observations of profiles -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}
namespace Profile
variable {o : X × Y → M} {ν : Measure X} {g : M → ℝ} {u : Profile X Y}

/-- Height contribution. The future is held
fixed while the height varies. -/
noncomputable def contribution (u : Profile X Y) (ψ : BorelFlow M) (o : X × Y → M)
    (t : ℝ) (g : M → ℝ) (x : X) (s : ℝ) :=
  u.value x s * g (ψ.act (t+s) (o (x,u.past)))

/-- Borel integrand. The orbit need only be
jointly measurable in time and phase. -/
theorem measurable_contribution (u : Profile X Y) (ψ : BorelFlow M)
    (ho : Measurable o) (t : ℝ) (hg : Measurable g) :
    Measurable (uncurry (u.contribution ψ o t g)) :=
  u.measurable.mul (hg.comp (ψ.measurable.comp
    ((measurable_const.add measurable_snd).prodMk
      (ho.comp (measurable_fst.prodMk measurable_const)))))

/-- Absolute integral at each future. The bound
is uniform in observation time and in the past coordinate. -/
theorem height_integral (ψ : BorelFlow M) (ho : Measurable o) (t : ℝ)
    (hg : Measurable g) (hb : ∀ p, |g p| ≤ L)
    (hk : 0 < K) (hr : 1 ≤ R) (hs : ∀ x s, R ≤ |s| → u.value x s = 0)
    (hu : ∀ x, HeightBound (u.value x) K) (x : X) :
    Integrable (u.contribution ψ o t g x) ∧
    (∫ s, |u.contribution ψ o t g x s|) ≤ (1 + 2*R)*K * |L| := by
  obtain ⟨hi,h⟩ := (hu x).integral
    (u.measurable.comp (measurable_const.prodMk measurable_id)) hk hr (hs x)
  have hd (s) : |u.contribution ψ o t g x s| ≤ |u.value x s| * |L| := by
    rw [contribution,abs_mul]
    exact mul_le_mul_of_nonneg_left ((hb _).trans (le_abs_self L)) (abs_nonneg _)
  have hm : Measurable (u.contribution ψ o t g x) :=
    (u.measurable_contribution ψ ho t hg).comp (measurable_const.prodMk measurable_id)
  have hv := hi.abs.mul_const |L|
  have ha := hv.mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hd s)
  refine ⟨ha,(integral_mono ha.abs hv hd).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

/-- Uniform observation bound. Integrate the
height estimate over the normalized future measure. -/
theorem observation_bound (ψ : BorelFlow M) (ho : Measurable o) (hn : ν univ = 1)
    (t : ℝ) (hg : Measurable g) (hb : ∀ p, |g p| ≤ L)
    (hk : 0 < K) (hr : 1 ≤ R) (hs : ∀ x s, R ≤ |s| → u.value x s = 0)
    (hu : ∀ x, HeightBound (u.value x) K) :
    Integrable (fun x => ∫ s, u.contribution ψ o t g x s) ν ∧
      |u.observe ψ o ν t g| ≤ (1 + 2*R)*K * |L| := by
  let _ : IsFiniteMeasure ν := ⟨by rw [hn]; exact ENNReal.one_lt_top⟩
  have hm : StronglyMeasurable (fun x => ∫ s, u.contribution ψ o t g x s) :=
    (u.measurable_contribution ψ ho t hg).stronglyMeasurable.integral_prod_right'
  have hf (x) : ‖∫ s, u.contribution ψ o t g x s‖ ≤ (1 + 2*R)*K * |L| := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Real.norm_eq_abs]
    exact (height_integral ψ ho t hg hb hk hr hs hu x).2
  have hi := (integrable_const (μ := ν) ((1+2*R)*K * |L|)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall hf)
  refine ⟨hi,?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono hi.norm (integrable_const _) hf).trans_eq (by simp [Measure.real,hn]))

end Profile
end Flows.Framework
