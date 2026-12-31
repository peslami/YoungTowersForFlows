module

public import Flows.Anosov.Scales.ScalesNestedCircuit

/-! # Exponential comparison of nested scales -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n m : ℕ} {l l' x y C : ℝ}
    {Q : Band P n l} {R : Band P' n l'}

variable {V : Volume M} {B δ : ℝ}

/-- Nested scale comparison.
Use contraction of the two short sides and the nested circuit estimate. -/
theorem nested (P : Parameters A) (P' : Parameters A.backward)
    (h : Reference A V) (T : ℝ) (hl : 0 < l) (hl' : 0 < l') (hB : 0 ≤ B)
    (he : P.q * exp (2*δ) < 1) (he' : P'.q * exp (2*δ) < 1) :
    ∃ L C H c : ℝ, 0 < L ∧ 0 < C ∧ 0 < H ∧ 0 < c ∧
    ∀ n m (Q : Band P n l) (D : Band P m l), Within Q D →
    ∀ (R : Band P' n l') (E : Band P' m l'), Paired Q R → Paired D E →
    Q.bothEnds h B δ T →
      let k := ((m-n:ℕ) : ℝ)
      let U := scale (Q.b-Q.a) (R.b-R.a) Q.whole
      let W := scale (D.b-D.a) (E.b-E.a) D.whole
      L*exp (-(C*k))*U ≤ W ∧ W ≤ H*exp (-(c*k))*U := by
  obtain ⟨v,G,N,b,hv,hG,hN,hb,hw⟩ := nested_widths (P' := P') (l' := l') P hl
  obtain ⟨K,hK,hf⟩ := nested_circuit P P' h T hl hl' hB he he'
  let η := min P.α P'.α
  have hη : 0 < η := lt_min P.interval P'.interval
  have hη' : η ≤ 1 := (min_le_left _ _).trans (P.smaller.trans P.unit).le
  have hm : 0 < max N K := lt_max_of_lt_left hN
  obtain ⟨L,C,H,c,hL,hC,hH,hc,hu⟩ := nested_scales hv hG hm hb hη hη'
  refine ⟨L,C,H,c,hL,hC,hH,hc,?_⟩
  intro n m Q D hd R E hq hd' hg k U W
  obtain ⟨hw₁,hw₂,hs₁,hs₂⟩ := hw n m Q D hd R E hq hd'
  obtain ⟨hf₁,hf₂⟩ := hf n m Q D hd R hq hg
  have hw' := sub_pos.mpr Q.hor
  have hs := sub_nonneg.mpr R.hor.le
  have hp := add_nonneg hw'.le hs
  have hr := div_nonneg (sub_nonneg.mpr D.hor.le) hw'.le
  have hk := le_max_right N K
  have hn := mul_le_mul_of_nonneg_right (le_max_left N K) (exp_pos (-(b*k))).le
  apply hu n m hd.time (Q.b-Q.a) (R.b-R.a) Q.whole (D.b-D.a) (E.b-E.a)
    D.whole ((D.b-D.a)/(Q.b-Q.a)) hp
  · exact (le_div_iff₀ hw').mpr hw₁
  · exact ((div_le_iff₀ hw').mpr hw₂).trans hn
  · rw [mul_add]
    exact add_le_add hw₁ hs₁
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hn hp)
    rw [mul_add]
    exact add_le_add hw₂ hs₂
  · exact hf₁.trans (mul_le_mul_of_nonneg_right hk (add_nonneg (abs_nonneg _) hp))
  exact hf₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk (add_nonneg hp (abs_nonneg _)))
    (rpow_nonneg hr η))

end Flows.Anosov.Scales
