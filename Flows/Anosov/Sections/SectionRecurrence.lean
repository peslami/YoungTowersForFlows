module

public import Flows.Anosov.Sections.SectionEndpointBounds
public import Flows.Anosov.Sections.SectionVisitLabels

/-! # Return bounds with the reference weights -/

@[expose] public section
open Set Real MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {U : Passage.Box A} {I : ArcCell} {J Z : Set ℝ}
    {ν σ : Measure ℝ} {G : M → ℝ} {a : ℝ} {γ : ℝ → M}

/-- Weighted visits on the interval of unstable labels.
Use the same reference weight as in the displacement estimates.
The chain is fixed once for each good initial label. -/
theorem BoxVisit.recurrence (h : BoxVisit U I J Z ν σ G a γ) (ha : 0 < a)
    {X : Type} [MeasurableSpace X] {ξ : Measure X} {l : X → ℝ} {F : X → X}
    {τ : X → ℝ} {T H r : ℝ} (hξ : ξ univ = 1) (hl : MeasurePreserving l ξ ν)
    (hF : MeasurePreserving F ξ ξ) (ht : Measurable τ) (hr : 0 < r)
    (hlow : ∀ᵐ x ∂ξ, r ≤ τ x) (hT : 0 ≤ T) (hH : 0 < H)
    (hc : ∀ᵐ x ∂ξ, VisitChain U G Z l F τ T H x) :
    RecurrentWeights ξ F τ (l ⁻¹' Z)
      (fun ε => referenceWeight A G a I.closed γ ε ∘ l) := by
  classical
  obtain ⟨ε₀,C,hε₀,hC,hw,hd,hv⟩ := h.controls T hT
  let K := max (2*C+H) (H * exp (H+2*C))
  have hK : 2*C+H ≤ K := le_max_left _ _
  have hK' : H * exp (H+2*C) ≤ K := le_max_right _ _
  refine RecurrentWeights.of_chains hξ hF ht (hl.measurable h.compact.measurableSet)
    ha ((show 0 < 2*C+H by positivity).trans_le hK) (mul_pos ha hr)
    (lt_min hε₀ zero_lt_one) ?_
  intro ε he he'
  have he₀ : ε ∈ Ioc (0:ℝ) ε₀ := ⟨he,(lt_min_iff.mp he').1.le⟩
  let v := referenceWeight A G a I.closed γ ε
  obtain ⟨hv₁,hv₂,hv₃,hv₄,_⟩ := hw ε he₀
  refine ⟨hv₁.comp hl.measurable,fun x => hv₂ (l x),
    hl.integrable_comp_of_integrable hv₃,?_,?_⟩
  · change (∫ x, v (l x) ∂ξ) ≤ K
    rw [← integral_map hl.measurable.aemeasurable
      (show AEStronglyMeasurable v (ξ.map l) by rw [hl.map_eq]; exact hv₃.aestronglyMeasurable),
      hl.map_eq]
    exact hv₄.trans (by linarith)
  filter_upwards [hc,ae_all_iff.mpr (fun i : ℕ =>
    (hF.iterate i).quasiMeasurePreserving.ae hlow),ae_all_iff.mpr (fun i : ℕ =>
    (hF.iterate i).quasiMeasurePreserving.ae (hl.quasiMeasurePreserving.ae hv))] with x hx hxlow hx'
  obtain ⟨p,hp⟩ := hx
  let w := fun i : ℕ => v (l (F^[i] x))
  let W := fun i => (weight A G a ε (p i)).toReal
  let u := fun i : ℕ => (l ⁻¹' Z).indicator (v ∘ l) (F^[i] x)
  have hw' (i : ℕ) : 1 ≤ w i := hv₂ _
  have hc' (i : ℕ) :
      deficit A G a (p i) ≠ ∞ ∧ W i / w i ∈ Icc (exp (-C*ε)) (exp (C*ε)) := by
    obtain ⟨y,hy,s,hs,heq⟩ := (hp i).1
    unfold W
    rw [heq]
    exact (hx' i).2.2 ε he₀ y hy s hs
  have hends (i : ℕ) := compare_ends (hw' i) (hc' i).2
  let b := fun i : ℕ => total A G (τ (F^[i] x)) (p i)
  have hb (i : ℕ) : b i ≤ H ∧ ((b i ≤ 0 ∧ u i = 0) ∨ u i = w i) ∧ 0 ≤ u i := by
    have hz := (hp i).2.2
    by_cases hZ : l (F^[i] x) ∈ Z
    · rw [indicator_of_mem hZ] at hz
      have eq : u i = w i := indicator_of_mem (show F^[i] x ∈ l ⁻¹' Z from hZ) _
      exact ⟨hz,.inr eq,(zero_le_one.trans (hw' i)).trans_eq eq.symm⟩
    rw [indicator_of_notMem hZ] at hz
    have eq : u i = 0 := indicator_of_notMem (show F^[i] x ∉ l ⁻¹' Z from hZ) _
    exact ⟨hz.trans hH.le,.inl ⟨hz,eq⟩,eq.ge⟩
  have hr' (i : ℕ) : W (i+1) / W i ≤ exp (ε * (b i - a * τ (F^[i] x))) := by
    let t := τ (F^[i] x)
    have hh : total A (fun y => G y - a) t (p i) = b i - a*t := by
      change _ = total A G t (p i) - a*t
      rw [total,total,intervalIntegral.integral_sub (h.visit.integrable A (p i) _ _)
        intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t a]
    have hu := (hd ε he₀ (p i) (hc' i).1 t (hr.le.trans (hxlow i))).2.2
    rw [hh] at hu
    unfold W
    rw [(hp i).2.1]
    exact hu
  constructor
  · have hv' := (div_le_iff₀ (hends 0).1).mp (hr' 0)
    have hl' := (hw' 1).trans (hends 1).2.1
    refine first_return_weight he hK (zero_le_one.trans (hw' 0)) hl' (hends 0).2.2 (hv'.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub (hb 0).1 le_rfl) he.le))
      (hends 0).1.le
  intro n hn
  exact endpoint_bounds he (lt_min_iff.mp he').2.le hC hH (mul_pos ha hr) hK hK'
    hw' (fun i => (hb i).2.2) (fun i => (hc' i).2)
    (fun i => visit_step he (lt_min_iff.mp he').2.le ha hr (hxlow i) hH hC
      (zero_le_one.trans (hw' i)) (hends i).1 (hends i).2.2 (hb i).1 (hb i).2.1 (hr' i)) n hn

end Flows.Anosov.Records
