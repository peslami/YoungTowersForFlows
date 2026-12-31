module

public import Flows.Anosov.Sections.SectionVisitChain

/-! # Positive mass of the visit set -/

@[expose] public section
open Set Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Records
variable {X : Type} [MeasurableSpace X] {ξ : Measure X}
    {F : X → X} {τ : X → ℝ} {Z : Set X} {K c a ε₀ : ℝ}

/-- Positive mass of the visit labels.
Avoiding every visit would force the reference weight below one. -/
theorem positive_labels {w : X → ℝ} {ε : ℝ} (hξ : ξ univ = 1)
    (hF : MeasurePreserving F ξ ξ) (he : 0 < ε) (hc : 0 < c)
    (hw : ∀ x, 1 ≤ w x)
    (h : ∀ᵐ x ∂ξ, ∀ n : ℕ, 1 ≤ n →
      w (F^[n] x) ≤ exp (ε * (K - c * n)) * w x +
        K * ε * ∑ i ∈ Finset.range n, Z.indicator w (F^[i] x)) :
    0 < ξ Z := by
  classical
  by_contra! hn
  have hm : ∀ᵐ x ∂ξ, x ∉ Z := by simpa [ae_iff] using nonpos_iff_eq_zero.mp hn
  have hs : ∀ᵐ x ∂ξ, ∀ i : ℕ, F^[i] x ∉ Z :=
    ae_all_iff.mpr fun i => (hF.iterate i).quasiMeasurePreserving.ae hm
  have : NeZero ξ := ⟨by intro hh; simp [hh] at hξ⟩
  obtain ⟨x,hx,hx'⟩ := (h.and hs).exists
  obtain ⟨n,hn⟩ := exists_nat_gt ((ε * K + log (w x)) / (ε * c))
  have h₁ := (div_lt_iff₀ (mul_pos he hc)).mp hn
  have h₂ := (hw _).trans (hx (n+1) (Nat.succ_pos _))
  simp only [indicator_of_notMem (hx' _),Finset.sum_const_zero,mul_zero,add_zero] at h₂
  have h₃ := exp_log (zero_lt_one.trans_le (hw x))
  rw [← h₃,← exp_add,one_le_exp_iff,Nat.cast_succ] at h₂
  linarith only [h₁,h₂,mul_pos he hc]

/-- Recurrence from the chain bounds.
The exponential moment uses a single admissible exponent. -/
theorem RecurrentWeights.of_chains {w : ℝ → X → ℝ} (hξ : ξ univ = 1)
    (hF : MeasurePreserving F ξ ξ) (ht : Measurable τ) (hz : MeasurableSet Z)
    (ha : 0 < a) (hK : 0 < K) (hc : 0 < c) (h₀ : 0 < ε₀)
    (h : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Measurable (w ε) ∧ (∀ x, 1 ≤ w ε x) ∧ Integrable (w ε) ξ ∧
      (∫ x, w ε x ∂ξ) ≤ K ∧ ∀ᵐ x ∂ξ, exp (a * ε * τ x) ≤ exp (K * ε) * w ε x ∧
        ∀ n : ℕ, 1 ≤ n →
          w ε (F^[n] x) ≤ exp (K * ε * n) * w ε x ∧
          w ε (F^[n] x) ≤ exp (ε * (K - c * n)) * w ε x +
            K * ε * ∑ i ∈ Finset.range n, Z.indicator (w ε) (F^[i] x)) :
    RecurrentWeights ξ F τ Z w := by
  obtain ⟨ε,he,he'⟩ := exists_between h₀
  obtain ⟨_,hw,hi,_,hb⟩ := h ε he he'
  refine ⟨⟨a * ε,mul_pos ha he,?_⟩,hz,?_,K,c,ε₀,hK,hc,h₀,?_⟩
  · refine (hi.const_mul (exp (K * ε))).mono'
      (measurable_const.mul ht).exp.aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact hx.1
  · exact positive_labels (K := K) hξ hF he hc hw (hb.mono fun x hx n hn => (hx.2 n hn).2)
  intro δ hd hd'
  obtain ⟨hm,hv,hj,hb',hs⟩ := h δ hd hd'
  exact ⟨hm,hv,hj,hb',fun n hn => hs.mono fun x hx => hx.2 n hn⟩

end Flows.Anosov.Records
