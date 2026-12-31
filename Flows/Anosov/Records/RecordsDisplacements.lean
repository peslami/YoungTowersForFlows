module

public import Flows.Anosov.Records.RecordsAtScale

/-! # Two witnesses and the displacement estimate -/

@[expose] public section
open Set MeasureTheory Metric
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
open Real Visits Transverse ArcPartitions
variable {P : Parameters A} {P' : Parameters A.backward} {V : Volume M} {v : Reference A V}
    {ν σ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {δ b b₁ D C c l p q : ℝ} {I : ArcCell} {K : ℕ}

/-- Displacements from records.
Apply the uniform assignment and the jump estimate at each small scale. -/
theorem record_displacements {U : Passage.Box A} {x y t T u w L L' : ℝ}
    {F : ArcPartitions I (fun i => travelled A (A.act t ∘ arc U x y) I.left (K*i)) l}
    (R : CellPairs F P P' U u w L L' K)
    (g : Estimates v δ b b₁ D C c ν (A.act t ∘ arc U x y) F)
    (hD : 0 < D) (hl : 0 < L) (hl' : 0 < L') (he : P.q * exp (2*δ) < 1)
    (he' : P'.q * exp (2*δ) < 1) (ht : |t| ≤ T)
    (hx : x ∈ ball (0:ℝ) U.r) (hy : y ∈ Icc u w)
    (hf : Carries P v δ) (hg : Carries P' (reverse_reference v) δ)
    (hpq : p < q) (hj : Icc p q ⊆ Icc u w)
    (hν : IntervalBounds ν I.closed) (hσ : IntervalBounds σ (Icc p q))
    (hm : σ.real (Icc p q) = 1)
    (hv : ∀ᵐ a ∂σ, a ∈ Icc p q) (hi : I.closed ⊆ labels U) (hu : Icc u w ⊆ labels U)
    (hk : 0 < K) (hC : 0 < C) (hc : 0 < c)
    {Z : Set ℝ} (hz : MeasurableSet Z)
    (hs : Z ⊆ level A (signed (divergence v) δ true) I (A.act t ∘ arc U x y) b)
    {ε₀ B : ℝ} {W : ℝ → ℝ → ℝ} (hε : 0 < ε₀) (hB : 0 ≤ B)
    (hw : ∀ ε ∈ Ioc 0 ε₀, Integrable (W ε) ν ∧ Integrable (fun x => W ε x ^ 2) ν ∧
      (∀ᵐ x ∂ν, 0 < W ε x) ∧
      ∀ᵐ x ∂ν, ∀ Q : ArcCell, Q.closed ⊆ I.closed → x ∈ Q.labels →
        (∫ r in Q.labels, W ε r ^ 2 ∂ν) ≤ B * W ε x ^ 2 * ν.real Q.labels) :
    Displacements (A.coefficients U.b).time I.closed (Icc u w) Z ν σ W := by
  rcases Z.eq_empty_or_nonempty with rfl|hne
  · exact empty_displacements _ _ _ _ _ _
  obtain ⟨L₀,W₀,H,a,hL,hW,hH,ha,hb,κ,E,hκ,hE,hjump⟩ :=
    paired_jumps R g hk hD hC hc hl hl' he he' ht hx hy
  obtain ⟨C₀,h₀,hupper⟩ := upper_records R g hb hH ha hD hl hl' he he' ht hx hy
  have hv' := hv.mono fun _ ha' => hj ha'
  obtain ⟨d₀,c₀,hd₀,hd₁,hc₀,hG⟩ :=
    assignment R g hD hl hl' he he' ht hx hy hf hg hpq hj hν hσ hm
      (hv'.mono fun _ ha' => hu ha') hi hb hL hW hH ha hk hC hc hne hs
  have hη : 0 < min P.α P'.α := lt_min P.interval P'.interval
  refine ⟨_,_,ε₀,d₀,c₀,max C₀ (1+2*((B+E)*scaleBound H a (κ/2))),hη,half_pos hκ,hε,hd₀,hc₀,
    zero_lt_one.trans_le (h₀.trans (le_max_left _ _)),?_⟩
  intro d hd _
  obtain ⟨G⟩ := hG d hd
  exact ⟨G.triples,G.at_scale ⟨hd.1,hd.2.trans hd₁.le⟩ hη.le h₀ R.nonneg hupper hz hv'
    hjump hb hk hH ha hκ hE g.measurable g.positive hB hw⟩

end Flows.Anosov.Records
