module

public import ErgodicTheory.Spectral.EigenPast
public import ErgodicTheory.NaturalExtension.NaturalExtension
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Removing the past from the eigenfunction on the base -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past
noncomputable section

/-- Closedness of functions of one coordinate.
Composition with a measure preserving map is an isometry on the
integral norm space. Completeness gives a closed range, and a
measurable representative on the target gives the desired function. -/
theorem factor_of_integral_approx {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    {μ : Measure A} {ν : Measure X} {π : A → X} {Z : A → ℂ}
    (hp : MeasurePreserving π μ ν) (hi : Integrable Z μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : X → ℂ, Integrable g ν ∧ (∫ p, ‖Z p - g (π p)‖ ∂μ) < ε) :
    ∃ W : X → ℂ, Measurable W ∧ Integrable W ν ∧ Z =ᵐ[μ] W ∘ π := by
  let P : Lp ℂ 1 ν → Lp ℂ 1 μ := Lp.compMeasurePreserving π hp
  have hP : Isometry P := Lp.isometry_compMeasurePreserving hp
  have hm : hi.toL1 Z ∈ range P := by
    rw [← hP.isClosedEmbedding.isClosed_range.closure_eq,Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨g,hg,he⟩ := h ε hε
    refine ⟨P (hg.toL1 g),mem_range_self _,?_⟩
    rw [L1.dist_eq_integral_dist]
    refine lt_of_eq_of_lt (integral_congr_ae ?_) he
    filter_upwards [hi.coeFn_toL1,Lp.coeFn_compMeasurePreserving (hg.toL1 g) hp,
      hp.quasiMeasurePreserving.ae hg.coeFn_toL1] with p hz hw hg'
    rw [dist_eq_norm,hz,show P (hg.toL1 g) p = _ from hw,comp_apply,hg']
  obtain ⟨W,hW⟩ := hm
  refine ⟨W,(Lp.stronglyMeasurable W).measurable,L1.integrable_coeFn W,hi.coeFn_toL1.symm.trans ?_⟩
  rw [← hW]
  exact Lp.coeFn_compMeasurePreserving W hp

variable {X ι : Type*} [MeasurableSpace X] [MeasurableSpace ι]
    {μ : Measure (X × (ℕ → ι))} {ν : Measure X} {F : X → X} {label : X → ι}
    {P : X → ℂ} {Z g : X × (ℕ → ι) → ℂ}

omit [MeasurableSpace X] [MeasurableSpace ι] in
/-- One fewer past symbol.
At fixed future the new symbol is fixed. Composing with
the forward return therefore reduces the required length
of the initial segment by one. -/
theorem past_prefix_step {n : ℕ}
    (h : ∀ x : X, ∀ y z : ℕ → ι, (∀ i < n+1, y i = z i) → g (x,y) = g (x,z))
    (F : X → X) (label : X → ι) (x : X) (y z : ℕ → ι) (he : ∀ i < n, y i = z i) :
    g (forward F label (x,y)) = g (forward F label (x,z)) := by
  apply h
  rintro (_ | i) hi
  · rfl
  exact he i (Nat.lt_of_succ_lt_succ hi)

/-- Preservation of the approximation error.
The inverse phase at the current future cancels the phase
in the base equation and has modulus one. -/
theorem eigen_future_step (hf : MeasurePreserving (forward F label) μ μ)
    (hp : Measurable P) (hu : ∀ x, ‖P x‖ = 1) (hi : Integrable Z μ)
    (he : ∀ᵐ p ∂μ, Z (forward F label p) = P p.1 * Z p)
    (hm : Measurable g) (hg : Integrable g μ) :
    let w := fun p => (P p.1)⁻¹ * g (forward F label p)
    Measurable w ∧ Integrable w μ ∧
      (∫ p, ‖Z p - w p‖ ∂μ) = ∫ p, ‖Z p - g p‖ ∂μ := by
  intro w
  have hw : Measurable w := (hp.comp measurable_fst).inv.mul (hm.comp hf.measurable)
  have h := hf.integrable_comp_of_integrable hg
  refine ⟨hw,h.norm.mono' hw.aestronglyMeasurable (Eventually.of_forall fun p => ?_),?_⟩
  · simp [w,hu]
  have ht := integral_map hf.measurable.aemeasurable
    ((hi.sub hg).norm.aestronglyMeasurable.mono_measure hf.map_eq.le)
  rw [hf.map_eq] at ht
  refine Eq.trans (integral_congr_ae ?_) ht.symm
  filter_upwards [he] with p hz
  have hn : P p.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  change ‖Z p - w p‖ = ‖Z (forward F label p) - g (forward F label p)‖
  rw [hz,← show (P p.1)⁻¹ * (P p.1 * Z p - g (forward F label p)) = Z p - w p by
    rw [mul_sub,inv_mul_cancel_left₀ hn],norm_mul,norm_inv,hu,inv_one,one_mul]

/-- Removing a finite past.
Apply the inverse phase and the forward return once for
each symbol. At length zero, evaluate at a measurable choice
of past and use the future marginal to recover integrability. -/
theorem eigen_future_finite (hf : MeasurePreserving (forward F label) μ μ)
    (hl : Measurable label) (hx : MeasurePreserving Prod.fst μ ν)
    (hp : Measurable P) (hu : ∀ x, ‖P x‖ = 1) (hi : Integrable Z μ)
    (he : ∀ᵐ p ∂μ, Z (forward F label p) = P p.1 * Z p)
    (n : ℕ) (hm : Measurable g) (hg : Integrable g μ)
    (hn : ∀ x : X, ∀ y z : ℕ → ι, (∀ i < n, y i = z i) → g (x,y) = g (x,z)) :
    ∃ w : X → ℂ, Integrable w ν ∧
      (∫ p, ‖Z p - w p.1‖ ∂μ) = ∫ p, ‖Z p - g p‖ ∂μ := by
  induction n generalizing g with
  | zero =>
    let w := fun x => g (x,fun _ => label x)
    have hw : Measurable w :=
      hm.comp (measurable_id.prodMk (measurable_pi_iff.mpr fun _ => hl))
    have h : g = w ∘ Prod.fst := by
      funext p
      exact hn p.1 p.2 _ (fun _ h => False.elim (Nat.not_lt_zero _ h))
    refine ⟨w,(hx.integrable_comp hw.aestronglyMeasurable).mp (h ▸ hg),?_⟩
    rw [h]
    rfl
  | succ n ih =>
    obtain ⟨hw,hj,ht⟩ := eigen_future_step hf hp hu hi he hm hg
    obtain ⟨w,hw',he'⟩ := ih hw hj (fun x y z h =>
      congrArg ((P x)⁻¹ * ·) (past_prefix_step hn F label x y z h))
    exact ⟨w,hw',he'.trans ht⟩

/-- Dependence on the future.
Approximate in the integral norm by functions of a finite past.
Removing the symbols preserves the error, so the original
coefficient belongs to the closed range of the future projection. -/
theorem eigen_future [IsFiniteMeasure μ] (hf : MeasurePreserving (forward F label) μ μ)
    (hl : Measurable label) (hx : MeasurePreserving Prod.fst μ ν)
    (hp : Measurable P) (hu : ∀ x, ‖P x‖ = 1) (hi : Integrable Z μ)
    (he : ∀ᵐ p ∂μ, Z (forward F label p) = P p.1 * Z p) :
    ∃ W : X → ℂ, Measurable W ∧ Integrable W ν ∧ Z =ᵐ[μ] W ∘ Prod.fst := by
  apply factor_of_integral_approx hx hi
  intro ε hε
  obtain ⟨n,g,hm,hg,hn,ha⟩ := eigen_past_approx hi hε
  obtain ⟨w,hw,ht⟩ := eigen_future_finite hf hl hx hp hu hi he n hm hg hn
  exact ⟨w,hw,ht.trans_lt ha⟩

/-- Future coefficient on a natural extension.
Use invariance of the joint measure and its prescribed future
marginal. The phase depends on the future alone. -/
theorem NaturalExtension.eigen_future {Y : Type*} [MetricSpace X]
    {B : BranchData X Y ι} {q : ι → X → ℝ} {A : ι → Set X} {ζ : ℝ}
    (E : NaturalExtension B q F A ν ζ)
    (hp : Measurable P) (hu : ∀ x, ‖P x‖ = 1) (hi : Integrable Z E.m)
    (he : ∀ᵐ p ∂E.m, Z (forward F E.label p) = P p.1 * Z p) :
    ∃ W : X → ℂ, Measurable W ∧ Integrable W ν ∧ Z =ᵐ[E.m] W ∘ Prod.fst := by
  let _ : IsFiniteMeasure E.m := ⟨by rw [← Measure.snd_univ,E.mass]; exact ENNReal.one_lt_top⟩
  exact Flows.Framework.eigen_future E.preserves E.measurable_label
    ⟨measurable_fst,E.marginal⟩ hp hu hi he

end
end Flows.Framework
