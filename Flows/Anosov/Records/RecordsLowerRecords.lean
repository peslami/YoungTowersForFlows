module

public import Flows.Anosov.Records.RecordsMeasuredStopping

/-! # Large circuits at stopping times -/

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

/-- Lower estimate on records.
Use both end estimates and the measured interval portions. -/
theorem lower_records {U : Passage.Box A} {x y t T u w L L' : ℝ}
    {F : ArcPartitions I (fun i => travelled A (A.act t ∘ arc U x y) I.left (K*i)) l}
    (R : CellPairs F P P' U u w L L' K)
    (g : Estimates v δ b b₁ D C c ν (A.act t ∘ arc U x y) F)
    (hD : 0 < D) (hl : 0 < L) (hl' : 0 < L') (he : P.q * exp (2*δ) < 1)
    (he' : P'.q * exp (2*δ) < 1) (ht : |t| ≤ T)
    (hx : x ∈ ball (0:ℝ) U.r) (hy : y ∈ Icc u w)
    (hf : Carries P v δ) (hg : Carries P' (reverse_reference v) δ)
    (hpq : p < q) (hj : Icc p q ⊆ Icc u w)
    (hν : IntervalBounds ν I.closed) (hσ : IntervalBounds σ (Icc p q))
    (hm : σ.real (Icc p q) = 1) :
    let γ := A.act t ∘ arc U x y
    let h := height K δ (logJac v γ)
    let Z := level A (signed (divergence v) δ true) I γ b₁
    let τ := evaluate (A.coefficients U.b).time
    ∃ c₀ > 0, ∃ N : ℕ, ∀ n, N < K*n → ∀ Q ∈ (F.atBlock n).cells, Record h n Q.labels →
      (Q.labels ∩ Z).Nonempty → ∀ {ι : Type} (S : Stopping ν ι) i, S.piece i = Q.labels →
      ∀ r, Integrable (fun a => τ a ^ 2) (S.component r σ i) →
      c₀ * (R.value n Q)^2 ≤ ∫ a, τ a ^ 2 ∂S.component r σ i := by
  intro γ h Z τ
  obtain ⟨c₀,e,hc,he₀,N,hh⟩ := lower_circuit P P' v (T+1) hl hl' hD.le he he' hf hg hpq
  obtain ⟨B,hB,hb⟩ := portion_bound hν he₀
  obtain ⟨B',hB',hb'⟩ := portion_bound hσ he₀
  refine ⟨B^2*B'^2*c₀^2,by positivity,N,?_⟩
  intro n hn Q hq hr hz ι S i hi r ht'
  have hlower := hh (K*n) hn U u w hj Q (R.get n Q hq)
    ((R.get n Q hq).onCell.both_ends v ht hx hy (g.ends n Q hq hz hr))
  rw [← R.value_eq hq] at hlower
  refine hlower.square S i hi hB hB' hc (R.nonneg n Q) ?_ ?_ r ht'
  · exact fun E hE =>
      (hb _ (((F.atBlock n).sub _ hq).trans Ico_subset_Icc_self) ordConnected_Ico E hE).2
  intro G hG
  have hr' := (hb' _ (Subset.refl _) ordConnected_Icc G hG).2
  rwa [hm,div_one] at hr'

end Flows.Anosov.Records
