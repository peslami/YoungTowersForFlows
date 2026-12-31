module

public import Flows.Framework.Plaques.FixedBalance

/-! # Fixed-time equidistribution on a single unstable plaque -/

@[expose] public section
open MeasureTheory Set Filter Function Real
open scoped ENNReal
noncomputable section
namespace Flows.Framework
open Thickening
variable {X Y M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
    {μ : Measure M} {A B L K ξ γ α δ t c : ℝ} {g k : M → ℝ}
variable {ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {N : ℝ} {F : X → ℝ}

/-- Changing the observation. Charge the uniform
approximation error once on the plaque and once in the invariant integral. -/
theorem fixed_change [BorelSpace M] [BorelSpace X] (hμ : μ univ = 1)
    (hγ : 0 < γ) (ha : 0 < α) (y : Y)
    (hf : HolderControl F γ N) (hg : HolderControl g α L) (hk : HolderControl k 1 K)
    {E : ℝ} (he : ∀ p, |g p - k p| ≤ E) (t : ℝ) :
    |(∫ x, F x * g (ψ.act t (T.u (x,y))) ∂T.ν) -
      (∫ x, F x ∂T.ν) * (∫ p, g p ∂μ)| ≤
    |(∫ x, F x * k (ψ.act t (T.u (x,y))) ∂T.ν) -
      (∫ x, F x ∂T.ν) * (∫ p, k p ∂μ)| + 2*N*E := by
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  let o := fun x => ψ.act t (T.u (x,y))
  have ho : Measurable o :=
    (ψ.time t).comp (T.unstable_origin.comp (measurable_id.prodMk measurable_const))
  have hm := (hf.continuous hγ).measurable
  have hi (v : M → ℝ) {a b : ℝ} (ha : 0 < a) (hv : HolderControl v a b) :
      Integrable v μ ∧ Integrable (fun x => F x * v (o x)) T.ν := by
    have h₁ := (hv.continuous ha).measurable
    refine ⟨(integrable_const b).mono' h₁.aestronglyMeasurable (Eventually.of_forall hv.bound),
      (integrable_const (N*b)).mono' (hm.mul (h₁.comp ho)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)⟩
    rw [norm_mul]
    exact mul_le_mul (hf.bound x) (hv.bound _) (norm_nonneg _) hf.nonneg
  obtain ⟨hg₁,hg₂⟩ := hi g ha hg
  obtain ⟨hk₁,hk₂⟩ := hi k one_pos hk
  have h₁ : |(∫ x, F x * g (o x) ∂T.ν) - ∫ x, F x * k (o x) ∂T.ν| ≤ N*E := by
    rw [← integral_sub hg₂ hk₂, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := N*E) (Eventually.of_forall ?_)).trans_eq ?_
    · intro x
      rw [← mul_sub,norm_mul]
      exact mul_le_mul (hf.bound _) (by simpa using he (o x)) (norm_nonneg _) hf.nonneg
    · simp [Measure.real,T.mass]
  have h₂ : |(∫ x, F x ∂T.ν)*(∫ p, g p ∂μ) - (∫ x, F x ∂T.ν)*(∫ p, k p ∂μ)| ≤
      N*E := by
    rw [← mul_sub, ← integral_sub hg₁ hk₁, abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
    apply mul_le_mul _ _ (norm_nonneg _) hf.nonneg
    · simpa [Measure.real,T.mass] using norm_integral_le_of_norm_le_const
        (μ := T.ν) (Eventually.of_forall hf.bound)
    · refine (norm_integral_le_of_norm_le_const (C := E) (Eventually.of_forall ?_)).trans_eq ?_
      · intro p
        simpa using he p
      · simp [Measure.real,hμ]
  unfold o at h₁
  generalize ∫ x, F x * g (ψ.act t (T.u (x,y))) ∂T.ν = a at *
  generalize ∫ x, F x * k (ψ.act t (T.u (x,y))) ∂T.ν = b at *
  generalize (∫ x, F x ∂T.ν)*(∫ p, g p ∂μ) = u at *
  generalize (∫ x, F x ∂T.ν)*(∫ p, k p ∂μ) = v at *
  linarith only [h₁,h₂,abs_sub_le a b u,abs_sub_le b v u,abs_sub_comm u v]

/-- Corollary 21.7 (One unstable plaque at fixed time). The decay rate c
is the rate for thickened Lipschitz observations. The prefactor is chosen
before the past, density, observation and elapsed time. -/
theorem LipschitzPlaqueRate.fixed_plaque (hp : LipschitzPlaqueRate T μ ξ 2 A c)
    (hμ : μ univ = 1) (hB : FixedLayer ψ μ B) (hA : 0 < A) (hc : 0 < c)
    (hx : 0 < ξ) (hx' : ξ ≤ 1/2) (hγ : ξ ≤ γ) (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Y) (F : X → ℝ) (N : ℝ), HolderControl F γ N →
      ∀ (g : M → ℝ) (L : ℝ), HolderControl g α L → ∀ t : ℝ, 0 ≤ t →
      |(∫ x, F x * g (ψ.act t (T.u (x,y))) ∂T.ν) -
        (∫ p, g p ∂μ) * (∫ x, F x ∂T.ν)| ≤ C * exp (-α*c*t/(5/2+ξ)) * N * L := by
  let _ := T.phase_borel
  let _ := T.future.1
  have hb := hB.pos
  refine ⟨3*B+2*A*B+A+2,by positivity,?_⟩
  intro y F N hf g L hg t ht
  let δ := exp (-c*t/(5/2+ξ))
  obtain ⟨hd,hs,he⟩ := fixed_radius hc hx ht
  obtain ⟨hk,hu⟩ := hg.approximate ha ha' hd hs
  rw [mul_comm (∫ p, g p ∂μ)]
  refine (fixed_change hμ (hx.trans_le hγ) ha y hf hg hk hu t).trans
    ((add_le_add_left (hp.at_radius hB hA hx hx' hγ y hf hk hd hs he) _).trans_eq ?_)
  have hj : exp (-α*c*t/(5/2+ξ)) = δ^α := by
    unfold δ
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [hj, Real.rpow_sub_one hd.ne']
  change _ * δ * _ * (_ * (δ^α / δ)) + _ = _
  unfold δ
  field_simp

end Flows.Framework
