module

public import Flows.Anosov.Records.RecordsRawJump
public import Flows.Anosov.Records.RecordsEstimates

/-! # Jump estimates for paired passages -/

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

/-- Jump bounds.
Collect the integral and the comparison estimates on the enlarged set. -/
structure Jumps {f : ℕ → ℝ → ℝ} (F : ArcPartitions I f l)
    (h : ℕ → ℝ → ℝ) (s : ℕ → ArcCell → ℝ) (Z : Set ℝ)
    (ν : Measure ℝ) (κ R H a : ℝ) : Prop where
  integral : ∀ d > 0, ∀ m Q, F.Admissible h s d Z m Q →
    let μ := (ν Q.labels)⁻¹ • ν.restrict Q.labels
    let E := F.earlier h s d Z m Q
    let w := fun x => (d/F.cutScale h s d x)^κ
    IntegrableOn w E μ ∧ μ.real E ≤ (∫ x in E, w x ∂μ) ∧ (∫ x in E, w x ∂μ) ≤ R*(d/s m Q)^κ
  sum : ∀ d > 0, ∀ θ : ℝ, 0 < θ → ∀ r : ℝ, 1 ≤ r → ∀ x : ℝ,
    let g := fun i : F.times h s d Z r x => (d/s i.val ((F.atBlock i.val).containing x))^θ
    Summable g ∧ ∑' i, g i ≤ scaleBound H a θ * r^(-θ)

/-- Jump from waiting.
Apply the waiting estimate to the given scales. -/
theorem Estimates.jumps {L W H a : ℝ} {s : ℕ → ArcCell → ℝ}
    (g : Estimates v δ b b₁ D C c ν γ F)
    (hb : F.Bounds (height K δ (logJac v γ)) s
      (level A (signed (divergence v) δ true) I γ b₁) K L W H a)
    (hL : 0 < L) (hW : 0 < W) (hH : 0 < H) (ha : 0 < a)
    (hk : 0 < K) (hC : 0 < C) (hc : 0 < c) :
    ∃ κ R : ℝ, 0 < κ ∧ 0 < R ∧ Jumps F (height K δ (logJac v γ)) s
      (level A (signed (divergence v) δ true) I γ b₁) ν κ R H a := by
  obtain ⟨κ,hκ,R,h⟩ := hb.jump hL hW hk hC.le hc g.measurable
  refine ⟨κ,max 1 R,hκ,lt_max_of_lt_left zero_lt_one,?_,?_⟩
  · intro d hd m Q hq μ E w
    have hp := g.positive m Q hq.1
    have he : μ univ = 1 := by
      unfold μ
      rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
        ENNReal.inv_mul_cancel hp.ne' (measure_ne_top _ _)]
    have : IsFiniteMeasure μ := ⟨he.trans_lt ENNReal.one_lt_top⟩
    have hh := hd.trans hq.above
    obtain ⟨hi,hl,hu⟩ := h d hd m Q hq.1 hh μ (by simp [Measure.real_def,he])
      (g.waiting m Q hq.1 hq.2.1).2.2
    exact ⟨hi,hl,hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (div_nonneg hd.le hh.le) _))⟩
  intro d hd θ ht r hr x
  exact hb.sum hH ha hk (one_pos.trans_le hr) hd ht x

/-- For Lemma 15.3. Paired jumps.
Use both endpoint bounds to control the jump on paired cells. -/
theorem paired_jumps {U : Passage.Box A} {x y t T u w L L' : ℝ}
    {F : ArcPartitions I (fun i => travelled A (A.act t ∘ arc U x y) I.left (K*i)) l}
    (R : CellPairs F P P' U u w L L' K)
    (g : Estimates v δ b b₁ D C c ν (A.act t ∘ arc U x y) F)
    (hk : 0 < K) (hD : 0 < D) (hC : 0 < C) (hc : 0 < c)
    (hl : 0 < L) (hl' : 0 < L') (he : P.q * exp (2*δ) < 1)
    (he' : P'.q * exp (2*δ) < 1) (ht : |t| ≤ T)
    (hx : x ∈ ball (0:ℝ) U.r) (hy : y ∈ Icc u w) :
    let γ := A.act t ∘ arc U x y
    let h := height K δ (logJac v γ)
    let Z := level A (signed (divergence v) δ true) I γ b₁
    ∃ L₀ W H a : ℝ, 0 < L₀ ∧ 0 < W ∧ 0 < H ∧ 0 < a ∧
      F.Bounds h R.value Z K L₀ W H a ∧
      ∃ κ E : ℝ, 0 < κ ∧ 0 < E ∧ Jumps F h R.value Z ν κ E H a := by
  intro γ h Z
  obtain ⟨L₀,W,H,a,hL,hW,hH,ha,hb⟩ :=
    paired_record_bounds P P' v T hl hl' hD.le he he'
  have hf := hb I l _ F U u w K R Z t x y ht hx hy g.ends
  exact ⟨L₀,W,H,a,hL,hW,hH,ha,hf,g.jumps hf hL hW hH ha hk hC hc⟩

end Flows.Anosov.Records
