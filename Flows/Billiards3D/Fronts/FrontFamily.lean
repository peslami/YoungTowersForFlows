import Flows.Billiards3D.Fronts.FrontScalar

/-! # Summation of the estimates for single fronts -/

open Billiard3D MeasureTheory Set Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion
variable {T : Table} {h : T.FiniteHorizon} {P : Params} {𝕜 : Type} [RCLike 𝕜]
    {K A c α L t : ℝ} {g : Phase T → 𝕜}

/-- Integrals on one front.
Both integrals use the normalized front measure. Only the restriction
of the weight to the front needs to be Hölder. -/
theorem Starts.integrals {ℓ : StdPair} {f : E3 × E3 → 𝕜} {N : ℝ} (hs : Starts T P ℓ)
    (hf : HolderControl (fun x : ℓ.leaf => f x) P.γ N) (ha : 0 < α)
    (hg : HolderControl g α L) (h : T.FiniteHorizon) (t : ℝ) :
    Integrable f ℓ.meas ∧ Integrable (fun x => f x * g (observeAt h t x)) ℓ.meas ∧
    ‖∫ x, f x ∂ℓ.meas‖ ≤ N ∧ ‖∫ x, f x * g (observeAt h t x) ∂ℓ.meas‖ ≤ N*L := by
  have he := hs.pre.std.toIsGenStdPair
  have hm : MeasurableSet ℓ.leaf :=
    he.graph.isOpen.measurableSet.image_of_continuousOn_injOn
      (he.graph.continuousOn_phase.mono subset_closure) ℓ.phase_injective.injOn
  have hn : ℓ.meas univ = 1 := by
    rw [StdPair.meas,Measure.map_apply_of_aemeasurable he.aemeasurable_phase MeasurableSet.univ,
      preimage_univ]
    exact he.chartMeas_univ
  have : IsFiniteMeasure ℓ.meas := ⟨hn.trans_lt ENNReal.one_lt_top⟩
  have hc : ContinuousOn f ℓ.leaf :=
    continuousOn_iff_continuous_domRestrict.mpr (hf.continuous P.γ_pos)
  have hh := hc.aestronglyMeasurable (μ := ℓ.meas) hm
  rw [Measure.restrict_eq_self_of_ae_mem he.ae_leaf] at hh
  have hb : ∀ᵐ x ∂ℓ.meas, ‖f x‖ ≤ N := he.ae_leaf.mono fun x hx => hf.bound ⟨x,hx⟩
  have hu : Measurable (fun x => g (observeAt h t x)) :=
    (hg.continuous ha).measurable.comp (((flow h).time t).comp (project_meas h))
  have hw : ∀ᵐ x ∂ℓ.meas, ‖f x * g (observeAt h t x)‖ ≤ N*L := by
    filter_upwards [hb] with x hx
    rw [norm_mul]
    exact mul_le_mul hx (hg.bound _) (norm_nonneg _) hf.nonneg
  refine ⟨(integrable_const N).mono' hh hb,
    (integrable_const (N*L)).mono' (hh.mul hu.aestronglyMeasurable) hw,?_,?_⟩
  · simpa [Measure.real,hn] using norm_integral_le_of_norm_le_const hb
  · simpa [Measure.real,hn] using norm_integral_le_of_norm_le_const hw

variable {ι : Type*} {ℓ : ι → StdPair} {p N : ι → ℝ} {f : ι → E3 × E3 → 𝕜}

/-- Families with individually bounded weights.
The absolute coefficients times the boundary factors and the respective
Hölder bounds are summable. The rate is the rate for one front. -/
theorem FrontRate.family (hr : FrontRate h P 𝕜 K α A c) (ha : 0 < α)
    (hs : ∀ i, Starts T P (ℓ i)) (hl : ∀ i, Lip K (ℓ i))
    (hf : ∀ i, HolderControl (fun x : (ℓ i).leaf => f i x) P.γ (N i))
    (hp : Summable (fun i => |p i| * (1+(ℓ i).bdry) * N i))
    (hg : HolderControl g α L) (ht : 0 ≤ t) :
    Summable (fun i => p i • ∫ x, f i x ∂(ℓ i).meas) ∧
    Summable (fun i => p i • ∫ x, f i x * g (observeAt h t x) ∂(ℓ i).meas) ∧
    ‖(∑' i, p i • ∫ x, f i x * g (observeAt h t x) ∂(ℓ i).meas) -
      (∑' i, p i • ∫ x, f i x ∂(ℓ i).meas) * (∫ y, g y ∂vol h)‖ ≤
        A * (∑' i, |p i| * (1+(ℓ i).bdry) * N i) * exp (-c*t) * L := by
  have hu (i) := ((hs i).integrals (hf i) ha hg h t).2.2
  have hb (i) : |p i| ≤ |p i| * (1+(ℓ i).bdry) :=
    le_mul_of_one_le_right (abs_nonneg _)
      (le_add_of_nonneg_right (hs i).pre.std.toIsGenStdPair.bdry_nonneg)
  have hm : Summable (fun i => p i • ∫ x, f i x ∂(ℓ i).meas) := by
    refine Summable.of_norm_bounded hp fun i => ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hb i) (hu i).1 (norm_nonneg _) ((abs_nonneg _).trans (hb i))
  have ho : Summable (fun i => p i • ∫ x, f i x * g (observeAt h t x) ∂(ℓ i).meas) := by
    refine Summable.of_norm_bounded (hp.mul_right L) fun i => ?_
    rw [norm_smul,Real.norm_eq_abs,mul_assoc (|p i| * (1+(ℓ i).bdry))]
    exact mul_le_mul (hb i) (hu i).2 (norm_nonneg _) ((abs_nonneg _).trans (hb i))
  refine ⟨hm,ho,?_⟩
  have he := ho.hasSum.sub (hm.hasSum.mul_right (∫ y, g y ∂vol h))
  refine (he.norm_le_of_bounded (hp.hasSum.mul_right (A*exp (-c*t)*L)) ?_).trans_eq (by ring)
  intro i
  rw [smul_mul_assoc,← smul_sub,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hr _ (hs i) (hl i) _ _ (hf i) _ _ hg _ ht)
    (abs_nonneg _)).trans_eq (by ring)

/-- Summation over a family of fronts.
For a common bound on the initial weights, finite weighted boundary
and finite total mass suffice. -/
theorem FrontRate.family_uniform (hr : FrontRate h P 𝕜 K α A c) (ha : 0 < α)
    (hs : ∀ i, Starts T P (ℓ i)) (hl : ∀ i, Lip K (ℓ i))
    {H : ℝ} (hf : ∀ i, HolderControl (fun x : (ℓ i).leaf => f i x) P.γ H)
    (hn : ∀ i, 0 ≤ p i) (hp : Summable (fun i => p i*(1+(ℓ i).bdry)))
    (hg : HolderControl g α L) (ht : 0 ≤ t) :
    Summable (fun i => p i • ∫ x, f i x ∂(ℓ i).meas) ∧
    Summable (fun i => p i • ∫ x, f i x * g (observeAt h t x) ∂(ℓ i).meas) ∧
    ‖(∑' i, p i • ∫ x, f i x * g (observeAt h t x) ∂(ℓ i).meas) -
      (∑' i, p i • ∫ x, f i x ∂(ℓ i).meas) * (∫ y, g y ∂vol h)‖ ≤
        A * (∑' i, p i * (1+(ℓ i).bdry)) * exp (-c*t) * H * L := by
  have hw : Summable (fun i => |p i| * (1+(ℓ i).bdry) * H) := by
    simpa only [abs_of_nonneg (hn _)] using hp.mul_right H
  obtain ⟨hm,ho,he⟩ := hr.family ha hs hl hf hw hg ht
  refine ⟨hm,ho,he.trans_eq ?_⟩
  simp only [abs_of_nonneg (hn _),tsum_mul_right]
  ring

end Flows.Billiards3D.Front
