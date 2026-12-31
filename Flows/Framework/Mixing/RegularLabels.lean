module

public import Flows.Framework.Mixing.LandingLevels

/-! # Exceptional labels in the representation of the invariant mean -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}
universe v
variable [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {T : YoungStructure ψ X Y ι} {σ : SignedMeasure M} {C A a c δ : ℝ}
variable {μ : Measure M} {P d q t : ℝ} {g : M → ℝ}
variable {B : Type v} [MeasurableSpace B] {m : Measure B} {U : ProfileFamily B X Y}
namespace ProfileFamily

omit [MeasurableSpace Y] [MetricSpace Y] in
/-- Zero profile. Multiplication by zero gives
a regular profile on the original plaque, regardless of the
regularity of the original profile. -/
theorem zero_regular (u : Profile X Y) (hk : 0 < K) (ha : 0 < α)
    (ha' : α ≤ 1) (hr : 1 ≤ R) : (u.scale 0).Regular K α R := by
  have hz (a : ℝ) (h : 0 ≤ a) : HeightBound (fun _ => 0) a := by
    exact ⟨h,by simp,by simp [sq_nonneg]⟩
  refine ⟨hk,⟨ha,ha'⟩,hr,by simp [Profile.scale],?_,?_,?_⟩
  · intro x
    simpa only [Profile.scale,zero_mul] using hz K hk.le
  · intro x v _
    simpa only [Profile.scale,zero_mul,sub_zero] using hz (K * |v| ^ α) (by positivity)
  · intro x z
    simpa only [Profile.scale,zero_mul,sub_zero] using hz (K * dist x z ^ α) (by positivity)

omit [MetricSpace Y] in
/-- Measurable repair. Replace profiles by zero
on a measurable null set. The past and delay stay unchanged and
the repaired family agrees with the original one almost everywhere. -/
theorem repair (hk : 0 < K) (ha : 0 < α) (ha' : α ≤ 1) (hr : 1 ≤ R)
    (hu : ∀ᵐ b ∂m, (U.profile b).Regular K α R) :
    ∃ V : ProfileFamily B X Y, V.delay = U.delay ∧
      V.profile =ᵐ[m] U.profile ∧ ∀ b, (V.profile b).Regular K α R := by
  classical
  let s := toMeasurable m {b | ¬(U.profile b).Regular K α R}
  have hs : MeasurableSet s := measurableSet_toMeasurable _ _
  have hn : m s = 0 := (measure_toMeasurable _).trans (ae_iff.mp hu)
  let a := sᶜ.indicator (fun _ => (1 : ℝ))
  have hm : Measurable a := measurable_const.indicator hs.compl
  let V : ProfileFamily B X Y := {
    delay := U.delay
    profile b := (U.profile b).scale (a b)
    nonneg := U.nonneg
    clock := U.clock
    plaque := U.plaque
    values := (hm.comp (measurable_fst.comp measurable_fst)).mul U.values }
  have he (b) (hb : b ∉ s) : V.profile b = U.profile b := by
    simp [V,Profile.scale,a,hb]
  refine ⟨V,rfl,(measure_eq_zero_iff_ae_notMem.mp hn).mono he,fun b => ?_⟩
  by_cases hb : b ∈ s
  · change ((U.profile b).scale (a b)).Regular K α R
    rw [show a b = 0 by simp [a,hb]]
    exact zero_regular _ hk ha ha' hr
  · rw [he b hb]
    exact of_not_not fun h => hb (subset_toMeasurable m _ h)

/-- Representation with levelwise exceptional
sets. One null set for the sum of the levels suffices for all
times and tests, since only regularity needs repair. -/
theorem represents_ae {w : ℕ → Measure B} (hd : 0 < d)
    (hp : 0 ≤ P) (hw : ∀ i : ℕ, w i univ ≤ ENNReal.ofReal (P * Real.exp (-d*i)))
    (hi : ∀ i : ℕ, ∀ᵐ b ∂w i, U.delay b = i)
    (hk : 0 < K) (ha : 0 < α) (ha' : α ≤ 1) (hr : 1 ≤ R)
    (hu : ∀ i, ∀ᵐ b ∂w i, (U.profile b).Regular K α R)
    (he : ∀ L g, FlowTest ψ L g → ∀ t : ℝ, 0 ≤ t →
      (∑' i, ∫ b, U.delayed ψ T.u T.ν t g b ∂w i) = ∫ x, g x ∂μ) :
    ∃ V : ProfileFamily B X Y, Represents T μ V (Measure.sum w) K α R (d/2) := by
  obtain ⟨V,hv,hae,hreg⟩ := repair hk ha ha' hr (Measure.ae_sum_iff.mpr hu)
  refine ⟨V,V.represents hd hp hw (by rw [hv]; exact hi) hreg ?_⟩
  intro L g hg t ht
  refine Eq.trans (tsum_congr fun i => ?_) (he L g hg t ht)
  apply integral_congr_ae
  filter_upwards [Measure.ae_sum_iff.mp hae i] with b hb
  simp only [delayed,hv,hb]

end ProfileFamily
end Flows.Framework
