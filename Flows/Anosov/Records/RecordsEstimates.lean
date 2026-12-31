module

public import Flows.Anosov.Records.RecordsCellTest

/-! # Uniform waiting and enlargement -/

@[expose] public section
open Set Real Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Visits Transverse Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {α H δ : ℝ}
    {P : Parameters A} {V : Volume M} {I : ArcCell} {K : ℕ} {l : ℝ}

/-- For Lemma 15.2. Record estimates.
Collect the waiting and enlargement assertions. -/
structure Estimates (v : Reference A V) (δ b b₁ D C c : ℝ) (ν : Measure ℝ) (γ : ℝ → M)
    (F : ArcPartitions I (fun i => travelled A γ I.left (K*i)) l) : Prop where
  measurable : MeasurableSet (level A (signed (divergence v) δ true) I γ b₁)
  enlarge : level A (signed (divergence v) δ true) I γ b ⊆
    level A (signed (divergence v) δ true) I γ b₁
  positive : ∀ n, ∀ Q ∈ (F.atBlock n).cells, 0 < ν Q.labels
  waiting : ∀ n, ∀ Q ∈ (F.atBlock n).cells,
    let h := height K δ (logJac v γ)
    let ξ := (ν Q.labels)⁻¹ • ν.restrict Q.labels
    Record h n Q.labels →
      (∀ᵐ x ∂ν, x ∈ Q.labels → ∃ j, Hit h F.cell n x j) ∧
      (∀ j : ℕ, ξ.real {x | x ∈ Q.labels ∧ Late h F.cell n j x} ≤
        C * exp (-(c*↑(K*j:ℕ)))) ∧
      ∀ j : ℕ, ξ.real {x | j < delay h F.cell n x} ≤ C * exp (-(c*↑(K*j:ℕ)))
  mass : ∀ n, ∀ Q ∈ (F.atBlock n).cells,
    (Q.labels ∩ level A (signed (divergence v) δ true) I γ b).Nonempty →
    1/2 ≤ ((ν Q.labels)⁻¹ • ν.restrict Q.labels).real
      (level A (signed (divergence v) δ true) I γ b₁)
  ends : ∀ n, ∀ Q ∈ (F.atBlock n).cells,
    (Q.labels ∩ level A (signed (divergence v) δ true) I γ b₁).Nonempty →
    Record (height K δ (logJac v γ)) n Q.labels →
      ∀ z ∈ Q.labels, ∀ i ≤ K*n, v.jac i (γ z) ≤ D*exp (2*δ*i) ∧
        v.jac i (γ z)/v.jac (K*n:ℕ) (γ z) ≤ D*exp (2*δ*((K*n:ℕ) - (i:ℝ)))

/-- Uniform estimates.
Apply the two cell estimates with one set of constants. -/
theorem uniform_estimates {b ρ k D₀ c E : ℝ} (v : Reference A V)
    (hv : ∀ x, DifferentiableAt ℝ (fun t => log (v.jac t x)) 0)
    (ha : 0 < α) (hF : Framework.HolderControl (divergence v) α H)
    (hl : 0 < l) (hb : 0 < b) (hd : 0 ≤ δ) (hK : 0 < K)
    (hr : 0 < ρ) (hk : 0 < k) (hD : 0 < D₀) (hc : 0 < c) (hE : 0 < E) :
    ∃ b₁ D C : ℝ, b ≤ b₁ ∧ 0 < D ∧ 0 < C ∧
      ∀ (I : ArcCell) (γ : ℝ → M), A.UnstableSegment γ I.left I.right →
      ∀ (F : ArcPartitions I (fun i => travelled A γ I.left (K*i)) l)
        (ν : Measure ℝ) [IsFiniteMeasure ν],
      (∀ n, ∀ Q ∈ (F.atBlock n).cells, CellTest v δ ρ k D₀ c E ν γ Q (K*n)) →
      Estimates v δ b b₁ D C c ν γ F := by
  obtain ⟨C,hC,h⟩ := block_waiting v hv ha hF hl hK hr hk hD hc δ
  obtain ⟨b₁,D,hb₁,hd',h'⟩ := block_enlargement v hv ha hF hl hb hd hK hr hk hE
  refine ⟨b₁,D,C,hb₁,hd',hC,?_⟩
  intro I γ hγ F ν _ ht
  obtain ⟨hm,hi,hg⟩ := h' I γ hγ F
  refine ⟨hm,hi,fun n Q hq => pos_iff_ne_zero.mpr (ht n Q hq).1,?_,?_,
    fun n Q hq => (hg n Q hq).2⟩
  · intro n Q hq
    obtain ⟨hν,ξ,h₀,hc',hu,_⟩ := ht n Q hq
    exact h I γ hγ F ν n Q hq hν ⟨ξ,h₀,hc',hu⟩
  intro n Q hq hz
  obtain ⟨hν,ξ,h₀,hc',_,hu⟩ := ht n Q hq
  let : IsFiniteMeasure ξ := ⟨h₀.trans_lt ENNReal.one_lt_top⟩
  exact (hg n Q hq).1 hz ν hν ξ hc' hu

end Flows.Anosov.Records
