module

public import Flows.Anosov.Records.RecordsCutoff

/-! # Stopping on the enlarged level -/

@[expose] public section
open Set Real Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Visits Transverse Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {ν : Measure ℝ} [IsFiniteMeasure ν] {δ b b₁ D C c : ℝ}
    {P : Parameters A} {P' : Parameters A.backward} {V : Volume M}
    {I : ArcCell} {K : ℕ} {l : ℝ} {v : Reference A V} {γ : ℝ → M}
    {F : ArcPartitions I (fun i => travelled A γ I.left (K*i)) l}

/-- Half the mass.
Restore the original cell mass after enlargement. -/
theorem Estimates.half (g : Estimates v δ b b₁ D C c ν γ F)
    {m : ℕ} {Q : ArcCell} (hq : Q ∈ (F.atBlock m).cells)
    (hz : (Q.labels ∩ level A (signed (divergence v) δ true) I γ b).Nonempty) :
    let Z := level A (signed (divergence v) δ true) I γ b₁
    0 < ν (Q.labels ∩ Z) ∧ ν.real Q.labels ≤ 2*ν.real (Q.labels ∩ Z) := by
  intro Z
  have hp : 0 < ν.real Q.labels := ENNReal.toReal_pos (g.positive m Q hq).ne' (measure_ne_top _ _)
  have hh := g.mass m Q hq hz
  rw [Measure.real_def,smul_apply,smul_eq_mul,Measure.restrict_apply g.measurable,inter_comm,
    ENNReal.toReal_mul,ENNReal.toReal_inv,inv_mul_eq_div] at hh
  have hm : 1/2 * ν.real Q.labels ≤ ν.real (Q.labels ∩ Z) := (le_div_iff₀ hp).mp hh
  refine ⟨?_,by linarith⟩
  exact ENNReal.toReal_pos_iff.mp ((by positivity : (0:ℝ) < 1/2 * ν.real Q.labels).trans_le hm)
    |>.1

/-- Nonnegative scales.
Include the extension off the partition. -/
theorem CellPairs.nonneg {U : Passage.Box A} {u w L L' : ℝ}
    (R : CellPairs F P P' U u w L L' K) (n : ℕ) (Q : ArcCell) : 0 ≤ R.value n Q := by
  classical
  by_cases h : Q ∈ (F.atBlock n).cells
  · exact (R.positive h).le
  simp [CellPairs.value,h]

open ArcPartitions

/-- Measured stopping.
Obtain a disjoint family with the required times and square estimate. -/
theorem Estimates.stopping {U : Passage.Box A} {u w L L' : ℝ}
    {L₀ W H a : ℝ} (g : Estimates v δ b b₁ D C c ν γ F)
    (R : CellPairs F P P' U u w L L' K)
    (hb : F.Bounds (height K δ (logJac v γ)) R.value
      (level A (signed (divergence v) δ true) I γ b₁) K L₀ W H a)
    (hL : 0 < L₀) (hW : 0 < W) (hH : 0 < H) (ha : 0 < a)
    (hk : 0 < K) (hC : 0 < C) (hc : 0 < c) (N : ℕ) :
    let h := height K δ (logJac v γ)
    let Z := level A (signed (divergence v) δ true) I γ b
    let Z' := level A (signed (divergence v) δ true) I γ b₁
    ∃ d₀ κ E : ℝ, 0 < d₀ ∧ d₀ < 1 ∧ d₀ < R.value 0 I ∧ 0 < κ ∧ 0 < E ∧
    ∀ d ∈ Ioc 0 d₀,
      (∀ n, ∀ x ∈ I.labels, F.First h R.value d n x → N < K*n) ∧
      ∃ hs : ∀ᵐ x ∂ν, x ∈ I.labels → x ∈ Z' → ∃ j n, F.Precedes h R.value d j n x,
      ∀ m Q (hq : F.Admissible h R.value d Z' m Q), (Q.labels ∩ Z).Nonempty →
        ∃ hp : 0 < ν (Q.labels ∩ Z'),
          let S := ArcPartitions.stopping hq g.measurable hp g.positive hs
          ν.real Q.labels ≤ 2*ν.real S.Y ∧
          ∀ (M q : ℝ), 0 < q → ∀ (η : Measure ℝ) [IsFiniteMeasure η],
          ∀ τ : (ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ,
          Integrable (fun p => τ p ^ 2) ((S.triples M).prod (η.prod η)) →
          (∀ i : F.selected h R.value d Z' Q,
            q * (R.value i.val.1 i.val.2)^2 ≤ ∫ p, τ p ^ 2 ∂S.component M η i) →
          q * (2*E*(1 + scaleBound H a κ))^(-(2/κ)) * d^2 ≤
            ∫ p, τ p ^ 2 ∂(S.triples M).prod (η.prod η) := by
  intro h Z Z'
  have hpos : ∀ n, ∀ Q ∈ (F.atBlock n).cells, 0 < R.value n Q :=
    fun _ _ hq => R.positive hq
  obtain ⟨d₀,h₀,h₁,h₂,h₃⟩ := F.stopping_cutoff hpos N
  obtain ⟨κ,E,hκ,hE,hg⟩ := hb.squared hL hW hH ha hk hC.le hc g.measurable
    R.nonneg hpos g.positive (fun n Q hq hr => (g.waiting n Q hq hr).2.2)
  refine ⟨d₀,κ,E,h₀,h₁,h₂,hκ,hE,?_⟩
  intro d hd
  have hs := hb.stops hd.1 (hd.2.trans_lt h₂) ha hk
    (fun n Q hq hr => (g.waiting n Q hq hr).1)
  refine ⟨h₃ d hd.2 K hk h,hs,?_⟩
  intro m Q hq hz
  obtain ⟨hp,hm⟩ := g.half hq.1 hz
  exact ⟨hp,hm,hg d hd.1 m Q hq hp hs hm⟩

end Flows.Anosov.Records
