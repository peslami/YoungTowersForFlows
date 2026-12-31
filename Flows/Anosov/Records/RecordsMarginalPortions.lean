module

public import Flows.Anosov.Records.RecordsSupport
public import Flows.Anosov.Passages.TransverseMarginals

/-! # Uniform mass of interval portions -/

@[expose] public section
open Set Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Records
open Transverse
variable {ν σ : Measure ℝ} {e : ℝ} {U V I J : Set ℝ}

/-- One marginal.
Apply interval bounds at a fixed relative diameter. -/
theorem portion_bound (h : IntervalBounds ν U) (he : 0 < e) :
    ∃ L > 0, ∀ Q ⊆ U, OrdConnected Q → ∀ D, Portion D Q e →
      0 < ν.real D ∧ L ≤ ν.real D / ν.real Q := by
  obtain ⟨A,_,c,_,hA,_,hc,_,g⟩ := h
  refine ⟨c*e^A,by positivity,?_⟩
  intro Q hq ho D hd
  obtain ⟨hp,hb,_⟩ := g D Q hd.order ho hd.subset hq hd.inside
  exact ⟨hp,(mul_le_mul_of_nonneg_left
    (rpow_le_rpow he.le hd.length (zero_le_one.trans hA)) hc.le).trans hb⟩

variable [IsFiniteMeasure ν] [IsFiniteMeasure σ] {m : Measure (ℝ × ℝ)}
    {H : ℝ × ℝ → ℝ} {c C : ℝ}

/-- Two marginals.
Compare both normalized marginals with their reference measures. -/
theorem marginal_portions (g : Density m ν σ U V H c C)
    (hν : IntervalBounds ν U) (hσ : IntervalBounds σ V) (he : 0 < e)
    (hi : I ⊆ U) (hj : J ⊆ V) (hm : MeasurableSet I) (hn : MeasurableSet J)
    (ho : OrdConnected J) (hp : 0 < ν.real I) (hq : 0 < σ.real J) :
    let ξ := firstMarginal m I J I
    let ζ := secondMarginal m I J J
    ∃ L R : ℝ, 0 < L ∧ 0 < R ∧
      (∀ Q : ArcCell, Q.labels ⊆ I → ∀ D, Portion D Q.labels e →
        L ≤ ξ.real D / ξ.real Q.labels) ∧
      ∀ G, Portion G J e → R ≤ ζ.real G := by
  intro ξ ζ
  obtain ⟨L,hL,f⟩ := portion_bound hν he
  obtain ⟨R,hR,k⟩ := portion_bound hσ he
  have h₁ := div_pos g.lower g.upper
  have h₂ := (g.relative hi hi hj hm hm hn hp hq).1
  refine ⟨_,_,mul_pos h₁ hL,mul_pos h₁ hR,?_,?_⟩
  · intro Q hs D hd
    obtain ⟨hD,hf⟩ := f _ (hs.trans hi) ordConnected_Ico D hd
    have hQ := hD.trans_le (measureReal_mono hd.subset)
    unfold ξ
    rw [first_read m I J (hd.subset.trans hs) hd.measurable,
      first_read m I J hs measurableSet_Ico,div_div_div_cancel_right₀ h₂.ne']
    exact (mul_le_mul_of_nonneg_left hf h₁.le).trans
      (g.relative (hd.subset.trans (hs.trans hi)) (hs.trans hi) hj hd.measurable
        measurableSet_Ico hn hQ hq).2.1
  intro G hG
  have h' := (k J hj ho G hG).2
  unfold ζ
  rw [second_read m I J hG.subset hG.measurable]
  apply (mul_le_mul_of_nonneg_left h' h₁.le).trans
  apply (le_div_iff₀ h₂).mpr
  refine le_trans (mul_le_mul_of_nonneg_left (g.rectangle hi hj hm hn).2
    (mul_nonneg h₁.le (div_nonneg measureReal_nonneg hq.le))) ?_
  have hC := g.upper
  exact le_trans (le_of_eq (by field_simp : c/C * (σ.real G/σ.real J) *
    (C * (ν.real I * σ.real J)) = c * (ν.real I * σ.real G)))
    (g.rectangle hi (hG.subset.trans hj) hm hG.measurable).1

end Flows.Anosov.Records
