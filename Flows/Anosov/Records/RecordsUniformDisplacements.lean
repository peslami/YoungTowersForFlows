module

public import Flows.Anosov.Records.RecordsPrescribedPartitions
public import Flows.Anosov.Visits.VisitsDiskMarginals

/-! # Displacements on the distinguished rectangle -/

@[expose] public section
open Set MeasureTheory Metric
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
open Flows Visits Transverse Real
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ] {δ L : ℝ}
    {P : Parameters A} {P' : Parameters A.backward} {V : Volume M}

/-- Uniform displacements.
Combine the two witnesses and the measured atlas with the local square bound on the weights. -/
theorem uniform_displacements
    (hs : ∀ U ∈ P.s, exchange U ∈ P'.s) (hn : Narrow P.s L)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V) (hd : ∀ W : Chart M, Flow.Normal.Smooth W → ContDiffOn ℝ 2 (chartDensity V W) W.target)
    (hm : (∫ x, divergence v x ∂μ) = 0) (hδ : 0 < δ)
    (he₁ : P.q * exp (2*δ) < 1) (he₂ : P'.q * exp (2*δ) < 1)
    (hf : Carries P v δ) (hg : Carries P' (reverse_reference v) δ) (T : ℝ) :
    ∃ e > 0, ∀ U, ∀ hU : U ∈ P.s, L ≤ U.r → ∀ t : ℝ, |t| ≤ T →
    ∀ (I : ArcCell) (x y a d p q : ℝ), a < d → p < q → Icc p q ⊆ Icc a d →
      x ∈ I.closed → y ∈ Icc a d →
      I.closed ⊆ ball (0:ℝ) U.r → Icc a d ⊆ ball (0:ℝ) U.r →
      I.closed ⊆ ball x e → Icc a d ⊆ ball y e →
      let γ := A.act t ∘ arc U x y
      let ν := firstMarginal (B U hU).m I.closed (Icc p q) I.closed
      let σ := secondMarginal (B U hU).m I.closed (Icc p q) (Icc p q)
      ∀ Z, MeasurableSet Z →
      ∀ b > 0, Z ⊆ level A (signed (divergence v) δ true) I γ b →
      ∀ ε₀ C : ℝ, 0 < ε₀ → 0 ≤ C → ∀ W : ℝ → ℝ → ℝ,
      (∀ ε ∈ Ioc 0 ε₀, Integrable (W ε) ν ∧ Integrable (fun x => W ε x ^ 2) ν ∧
        (∀ᵐ x ∂ν, 0 < W ε x) ∧
        ∀ᵐ x ∂ν, ∀ Q : ArcCell, Q.closed ⊆ I.closed → x ∈ Q.labels →
          (∫ r in Q.labels, W ε r ^ 2 ∂ν) ≤ C * W ε x ^ 2 * ν.real Q.labels) →
      Displacements (A.coefficients U.b).time I.closed (Icc a d) Z ν σ W := by
  obtain ⟨K,e,H,hK,_,he',hH,g⟩ := uniform_partitions hs hn B hp he hμ v hd hm hδ T
  refine ⟨e,he',?_⟩
  intro U hU hL t ht I x y a d p q had hpq hj hx hy hI hJ hI' hJ' γ ν σ Z hz b hb hZ ε₀ C hε hC W hw
  obtain ⟨_,hl,F,⟨R⟩,hF⟩ := g U hU hL t ht I x y a d p q had hpq hj hx hy hI hJ hI' hJ'
  obtain ⟨b₁,D,C₁,c,_,hD,hC₁,hc,hest⟩ := hF b hb
  let G := B U hU
  let := G.first
  let := G.second
  let := G.finite
  have hν : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hσ : IsFiniteMeasure σ := by unfold σ; infer_instance
  have hi := hI.trans (inner_labels U)
  have hu := hJ.trans (inner_labels U)
  obtain ⟨_,_,_,hm',_,hv,hn',hs'⟩ := G.disk_marginals hi (hj.trans hu) measurableSet_Icc
    measurableSet_Icc (assigned_positive G.horizontal I.lt hI Ioo_subset_Icc_self)
    (assigned_positive G.vertical hpq (hj.trans hJ) Ioo_subset_Icc_self)
  exact record_displacements R hest hD (div_pos hl hH) (sub_pos.mpr had) he₁ he₂ ht
    (hI hx) hy hf hg hpq hj hn' hs' (by rw [measureReal_def,hm',ENNReal.toReal_one])
    hv hi hu hK hC₁ hc hz hZ hε hC hw

end Flows.Anosov.Records
