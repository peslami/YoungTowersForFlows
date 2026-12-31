import Flows.Billiards3D.Flow.MotionArc

/-! # Time integration from a point of the periodic phase space -/

open Set Billiard3D MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {hT : T.FiniteHorizon} {f : Phase T → ℝ≥0∞}

/-- Time integral along an orbit segment. -/
def sweep (hT : T.FiniteHorizon) (f : Phase T → ℝ≥0∞) (p : Phase T) (u : ℝ) :=
  ∫⁻ s in Ico 0 u, f (evolve hT s p)

/-- Measurable time integral with a variable upper limit. -/
theorem sweep_meas (hT : T.FiniteHorizon) (hf : Measurable f)
    {X : Type} [MeasurableSpace X] {p : X → Phase T} {u : X → ℝ}
    (hp : Measurable p) (hu : Measurable u) :
    Measurable (fun x => sweep hT f (p x) (u x)) := by
  have he : MeasurableSet {r : X × ℝ | 0 ≤ r.2 ∧ r.2 < u r.1} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hu.comp measurable_fst))
  have hm := ((hf.comp ((evolve_meas hT).comp
    (measurable_snd.prodMk (hp.comp measurable_fst)))).indicator he).lintegral_prod_right'
      (ν := volume)
  convert hm using 1
  funext x
  rw [sweep,← lintegral_indicator measurableSet_Ico]
  rfl

/-- An integrand bounded by one. -/
theorem sweep_bound (hT : T.FiniteHorizon) (hf : ∀ p, f p ≤ 1) (p : Phase T) (u : ℝ) :
    sweep hT f p u ≤ ENNReal.ofReal u := by
  refine (lintegral_mono (fun s => hf (evolve hT s p))).trans ?_
  rw [setLIntegral_const,one_mul,Real.volume_Ico,sub_zero]

/-- Splitting at a common endpoint. -/
theorem sweep_add (hT : T.FiniteHorizon) (hf : Measurable f)
    {p : Phase T} (hp : p ∈ domain T) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sweep hT f p (a+b) = sweep hT f p a + sweep hT f (evolve hT a p) b := by
  have he : (fun s => s + a) ⁻¹' Ico a (a+b) = Ico 0 b := by
    ext s
    simp only [mem_preimage,mem_Ico]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  have hd : Disjoint (Ico 0 a) (Ico a (a+b)) :=
    disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy.1
  have hm : Measurable (fun s => f (evolve hT s p)) :=
    hf.comp ((evolve_meas hT).comp (measurable_id.prodMk measurable_const))
  have ht := (measurePreserving_add_right volume a).setLIntegral_comp_preimage
    (measurableSet_Ico (a := a) (b := a+b)) hm
  rw [he] at ht
  unfold sweep
  rw [← Ico_union_Ico_eq_Ico ha (le_add_of_nonneg_right hb),lintegral_union measurableSet_Ico hd,
    ← ht]
  simp only [evolve_add hT _ _ hp]

/-- Translating the time origin by a fixed amount. -/
theorem sweep_shift (hT : T.FiniteHorizon) (f : Phase T → ℝ≥0∞)
    {p : Phase T} (hp : p ∈ domain T) (a b u : ℝ) :
    sweep hT (f ∘ evolve hT (-b)) (evolve hT (b+a) p) u =
      sweep hT f (evolve hT a p) u := by
  unfold sweep
  apply lintegral_congr
  intro s
  simp only [Function.comp_apply,evolve_add hT _ _ hp]
  rw [show -b + (s + (b+a)) = s+a by ring]

end Flows.Billiards3D.Section
