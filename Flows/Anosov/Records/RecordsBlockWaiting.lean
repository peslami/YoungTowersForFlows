module

public import Flows.Anosov.Records.RecordsInverseBlocks
public import Flows.Anosov.Records.RecordsRecurrent
public import Flows.Anosov.Records.RecordsEstimate

/-! # Waiting at partition times -/

@[expose] public section
open Set Real MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Transverse Visits Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {V : Volume M}
    {δ ρ η H l k C c : ℝ} {K : ℕ}

/-- Terminal comparison.
Compare each record with an arc carrying the inverse bound. -/
def TerminalComparison (v : Reference A V) (δ ρ k C c : ℝ)
    (ν : Measure ℝ) (γ : ℝ → M) (Q : ArcCell) (N : ℕ) :=
  ∃ ξ : Measure M, ξ univ = 1 ∧
    (∀ E, MeasurableSet E →
      k*(arcMeasure ν Q.labels γ).real (A.act N ⁻¹' E) ≤ ξ.real E) ∧
    ∀ t : ℝ, 0 ≤ t →
      (∫⁻ p, ENNReal.ofReal ((exp (-δ*t) * (v.jac t p)⁻¹)^ρ) ∂ξ) ≤
        ENNReal.ofReal (C * exp (-c*t))

/-- Block waiting.
Combine cell distortion with the inverse power estimate. -/
theorem block_waiting (v : Reference A V)
    (hv : ∀ p, DifferentiableAt ℝ (fun t => log (v.jac t p)) 0)
    (he : 0 < η) (hf : Framework.HolderControl (divergence v) η H) (hl : 0 < l)
    (hK : 0 < K) (hp : 0 < ρ) (hk : 0 < k) (hC : 0 < C) (hc : 0 < c) (δ : ℝ) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (I : ArcCell) (γ : ℝ → M), A.UnstableSegment γ I.left I.right →
      ∀ (P : ArcPartitions I (fun n => travelled A γ I.left (K*n)) l)
        (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ), ∀ Q ∈ (P.atBlock n).cells,
        ν Q.labels ≠ 0 → TerminalComparison v δ ρ k C c ν γ Q (K*n) →
        let h := height K δ (logJac v γ)
        let μ := (ν Q.labels)⁻¹ • ν.restrict Q.labels
        Record h n Q.labels →
          (∀ᵐ x ∂ν, x ∈ Q.labels → ∃ j, Hit h P.cell n x j) ∧
          (∀ j : ℕ, μ.real {x | x ∈ Q.labels ∧ Late h P.cell n j x} ≤
            B * exp (-(c*↑(K*j:ℕ)))) ∧
          ∀ j : ℕ, μ.real {x | j < delay h P.cell n x} ≤ B * exp (-(c*↑(K*j:ℕ))) := by
  obtain ⟨D,_,hg⟩ := distortion v hv he hf hl
  refine ⟨exp (ρ*(2*D)) * (k⁻¹*C),by positivity,?_⟩
  intro I γ hγ P ν _ n Q hq hm ht h μ hr
  obtain ⟨ξ,hξ,hT,hi⟩ := ht
  have : IsFiniteMeasure ξ := ⟨hξ.trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure μ :=
    ⟨by unfold μ; rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hm (measure_ne_top _ _)]; exact ENNReal.one_lt_top⟩
  have hQ : MeasurableSet Q.labels := measurableSet_Ico
  have h₀ : ContinuousOn γ Q.labels := fun x hx =>
    (hγ.smooth x (Ico_subset_Icc_self ((P.atBlock n).sub Q hq hx))).continuousAt.continuousWithinAt
  have hu := inverse_blocks v hv (hf.continuous he) hm (h₀.aemeasurable hQ) hk hC.le hT hi
  have hd : ∀ i ≤ n, ∀ x ∈ Q.labels, ∀ y ∈ Q.labels, h i x - h i y ≤ D := by
    intro i hi x hx y hy
    dsimp only [h,height]
    rw [add_sub_add_right_eq_sub]
    exact (le_abs_self _).trans (hg I γ hγ K P n Q hq _ (Nat.mul_le_mul_left K hi)
      x (Ico_subset_Icc_self hx) y (Ico_subset_Icc_self hy))
  have hb (x) (hx : x ∈ Q.labels) (i : ℕ) : x ∈ P.cell i x :=
    ((P.atBlock i).contains ((P.atBlock n).sub Q hq hx)).2
  have hμ : ∀ᵐ x ∂μ, x ∈ Q.labels := Measure.ae_smul_measure (ae_restrict_mem hQ) _
  obtain ⟨hw,hd'⟩ := hr.waiting hd hb hp.le (mul_pos hc (Nat.cast_pos.mpr hK)) hμ
    (fun j => (hu j).1) (fun j => (hu j).2)
  refine ⟨?_,?_,?_⟩
  · apply (ae_restrict_iff' hQ).mp
    apply (Measure.ae_ennreal_smul_measure_iff
      (ENNReal.inv_ne_zero.mpr (measure_ne_top ν Q.labels))).mp
    exact hw.mono fun _ hx => ⟨_,hx.1⟩
  · intro j
    rw [Nat.cast_mul,← mul_assoc c]
    exact hr.tail hd hb hp.le (hu j).1 (hu j).2
  · intro j
    rw [Nat.cast_mul,← mul_assoc c]
    exact hd' j

end Flows.Anosov.Records
