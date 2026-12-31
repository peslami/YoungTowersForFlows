module

public import Flows.Anosov.Records.RecordsLowerRecords

/-! # Assigning stopping families -/

@[expose] public section
open Set MeasureTheory Metric
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Scales
open Real Visits Transverse ArcPartitions


/-- Measured assignment.
Give each starting label a predecessor and its family. -/
structure Assignment {I : ArcCell} {l : ℝ} {f : ℕ → ℝ → ℝ}
    (F : ArcPartitions I f l) (h : ℕ → ℝ → ℝ) (s : ℕ → ArcCell → ℝ)
    (d : ℝ) (Z Y : Set ℝ) (ν σ : Measure ℝ) (τ : ℝ → ℝ → ℝ → ℝ → ℝ) (c : ℝ) where
  label : ℝ → F.origins h s d Z Y
  sets : ∀ j, MeasurableSet (label ⁻¹' {j})
  earlier : ∀ᵐ x ∂ν, x ∈ Z → x ∈ F.earlier h s d Y (label x).val.1 (label x).val.2
  family : ∀ j : F.origins h s d Z Y, Stopping ν (F.selected h s d Y j.val.2)
  piece : ∀ j i, (family j).piece i = i.val.2.labels
  mass : ∀ j, ν.real j.val.2.labels ≤ 2 * ν.real (family j).Y
  lower : ∀ j, c*d^2 ≤ ∫ p, evaluate τ p ^ 2
    ∂((family j).triples (s j.val.1 j.val.2 / d)).prod (σ.prod σ)

variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
variable {P : Parameters A} {P' : Parameters A.backward} {V : Volume M} {v : Reference A V}
    {ν σ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {δ b b₁ D C c l p q : ℝ} {I : ArcCell} {K : ℕ}

/-- Existence of assignments.
Combine the measurable labels and the stopping estimate. -/
theorem assignment {U : Passage.Box A} {x y t T u w L L' : ℝ}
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
    (hv : ∀ᵐ a ∂σ, a ∈ labels U) (hi : I.closed ⊆ labels U)
    {L₀ W H a : ℝ}
    (hb : F.Bounds (height K δ (logJac v (A.act t ∘ arc U x y))) R.value
      (level A (signed (divergence v) δ true) I (A.act t ∘ arc U x y) b₁) K L₀ W H a)
    (hL : 0 < L₀) (hW : 0 < W) (hH : 0 < H) (ha : 0 < a)
    (hk : 0 < K) (hC : 0 < C) (hc : 0 < c)
    {Z : Set ℝ} (hz : Z.Nonempty)
    (hs : Z ⊆ level A (signed (divergence v) δ true) I (A.act t ∘ arc U x y) b) :
    let γ := A.act t ∘ arc U x y
    let h := height K δ (logJac v γ)
    let Y := level A (signed (divergence v) δ true) I γ b₁
    ∃ d₀ c₀ : ℝ, 0 < d₀ ∧ d₀ < 1 ∧ 0 < c₀ ∧ ∀ d ∈ Ioc 0 d₀,
      Nonempty (Assignment F h R.value d Z Y ν σ (A.coefficients U.b).time c₀) := by
  classical
  intro γ h Y
  obtain ⟨B,hB,N,h₁⟩ := lower_records R g hD hl hl' he he' ht hx hy hf hg hpq hj hν hσ hm
  obtain ⟨d₀,κ,E,hd₀,hd₁,hd₂,hκ,hE,h₂⟩ :=
    g.stopping R hb hL hW hH ha hk hC hc N
  have hw : 0 ≤ scaleBound H a κ := by unfold scaleBound; positivity
  refine ⟨d₀,B * (2*E*(1 + scaleBound H a κ))^(-(2/κ)),hd₀,hd₁,by positivity,?_⟩
  intro d hd
  obtain ⟨hlong,hw',hstop⟩ := h₂ d hd
  obtain ⟨idx,hidx,hidx'⟩ := origin_label (hs.trans inter_subset_left)
    (hs.trans g.enlarge) hz (hd.2.trans_lt hd₂) g.measurable hw'
  let J := F.origins h R.value d Z Y
  have h₃ (j : J) := hstop _ _ j.property.1
    (j.property.2.mono (inter_subset_inter (Subset.refl _) hs))
  choose hp hh using h₃
  let S := fun j : J => ArcPartitions.stopping j.property.1 g.measurable (hp j) g.positive hw'
  refine ⟨⟨idx,hidx,hidx',S,fun _ _ => rfl,fun j => (hh j).1,?_⟩⟩
  intro j
  let r := R.value j.val.1 j.val.2 / d
  have hsub (i : F.selected h R.value d Y j.val.2) : (S j).piece i ⊆ labels U :=
    ((F.atBlock i.val.1).sub _ i.property.1).trans (Ico_subset_Icc_self.trans hi)
  obtain ⟨ha₁,ha₂⟩ := (S j).integrable U hsub hv r
  refine (hh j).2 r B hB σ (evaluate (A.coefficients U.b).time) ha₁ ?_
  intro i
  obtain ⟨z,hz',hfirst⟩ := i.property.2.2
  have hr := hfirst.1.1
  rw [cell,(F.atBlock i.val.1).containing_eq i.property.1 hz'.1] at hr
  have hlen := hlong i.val.1 z ((F.atBlock i.val.1).sub _ i.property.1 hz'.1) hfirst
  exact h₁ _ hlen _ i.property.1 hr ⟨z,hz'⟩ (S j) i rfl r (ha₂ i)

end Flows.Anosov.Records
