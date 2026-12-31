module

public import Flows.Anosov.Scales.ScalesNested

/-! # Leading term of the circuit on a subrectangle -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n : ℕ} {l l' x y z u : ℝ}
    {Q : Band P n l} {R : Band P' n l'}

variable {V : Volume M} {B δ T : ℝ}

/-- For Lemma 14.4. Two end bounds.
Control the Jacobian from the initial and terminal times. -/
def Band.bothEnds (Q : Band P n l) (h : Reference A V) (B δ T : ℝ) :=
  ∃ x ∈ Icc Q.a Q.b, ∃ y ∈ Icc Q.c Q.d, ∃ τ : ℝ, |τ| ≤ T ∧
    let p := A.act τ (disk Q.U.b (x,y))
    (∀ i : ℕ, i ≤ n → h.jac i p ≤ B * exp (2*δ*i)) ∧
    (∀ i : ℕ, i ≤ n → h.jac i p / h.jac n p ≤ B * exp (2*δ*(n-i:ℕ)))

/-- Fraction.
Integrate the normalized derivative on the oriented subinterval. -/
def Band.fraction (Q : Band P n l) (x z : ℝ) :=
  ∫ t in x..z, |deriv (coord Q.S.g n) t| / |coord Q.S.g n Q.d - coord Q.S.g n Q.c|

/-- Full circuit.
Take both complete coordinate intervals. -/
def Band.whole (Q : Band P n l) := (A.coefficients Q.U.b).time Q.a Q.b Q.c Q.d

/-- Subrectangle estimate.
Retain the orientation sign in the main term and the scale in the absolute bound. -/
theorem main_term (P : Parameters A) (P' : Parameters A.backward) (h : Reference A V)
    (T : ℝ) (hl : 0 < l) (hl' : 0 < l') (hB : 0 ≤ B)
    (he : P.q * exp (2*δ) < 1) (he' : P'.q * exp (2*δ) < 1) :
    ∃ C > 0, ∀ n (Q : Band P n l) (R : Band P' n l'), Paired Q R →
    Q.bothEnds h B δ T →
    ∀ i ∈ Icc R.c R.d, ∀ j ∈ Icc R.c R.d, ∀ z ∈ Icc Q.c Q.d, ∀ u ∈ Icc Q.c Q.d,
      let η := min P.α P'.α
      let w := Q.b-Q.a
      let s := R.b-R.a
      |circuit Q R i j z u - R.fraction i j * Q.fraction z u * (orientation Q R * Q.whole)| ≤
        C*(w+s)*|j-i|^η*|u-z|^η ∧
      |circuit Q R i j z u| ≤ C*scale w s Q.whole*|j-i|^η*|u-z|^η := by
  obtain ⟨K,hK,hf⟩ := stable_projection (P' := P') (l' := l') P h T hl hB he
  obtain ⟨G,hG,hr⟩ := unstable_projection (P := P) (l := l) P' h T hl' hB he'
  let η := min P.α P'.α
  have ha : 0 < η := lt_min P.interval P'.interval
  have hb : η ≤ 1 := (min_le_left _ _).trans (P.smaller.trans P.unit).le
  have hw : 0 < min l l' := lt_min hl hl'
  have hm := rpow_pos_of_pos hw η
  have hk : 0 ≤ 16 * max K G := by positivity
  obtain ⟨C,hC,hc⟩ := both_bounds (D := max P.D P'.D) ha hb hm hk
  refine ⟨C,hC,?_⟩
  rintro n Q R hp ⟨x,hx,y,hy,τ,ht,h₁,h₂⟩ i hi j hj z hz u hu
  have hq := Q.weight hy
  have hs := R.weight (hp.forward hx)
  have hl₁ : min l l' ≤ |R.d-R.c| :=
    (min_le_left l l').trans (hp.cutoffs.1.trans (le_abs_self _))
  have hl₂ : min l l' ≤ |Q.d-Q.c| :=
    (min_le_right l l').trans (hp.cutoffs.2.trans (le_abs_self _))
  have hm₁ := rpow_le_rpow hw.le hl₁ ha.le
  have hm₂ := rpow_le_rpow hw.le hl₂ ha.le
  have hd := R.stable_diameter hi hj
  have hf' := smaller_projection (abs_nonneg _) hd (abs_nonneg _) (Q.stable_diameter hz hu)
    ha (min_le_left _ _) (P.smaller.trans P.unit).le hK.le (le_max_left K G)
    (sub_nonneg.mpr Q.hor.le) (hf _ Q R hp x hx y hy τ ht h₁ i hi j hj z hz u hu)
  have hc₁ := left_mem_Icc.mpr Q.ver.le
  have hc₂ := right_mem_Icc.mpr Q.ver.le
  have hr' := smaller_projection (abs_nonneg _) hd (abs_nonneg _) (Q.stable_diameter hc₁ hc₂)
    ha (min_le_right _ _) (P'.smaller.trans P'.unit).le hG.le (le_max_right K G)
    (sub_nonneg.mpr R.hor.le) (hr _ Q R hp x hx y hy τ ht h₂ i hi j hj _ hc₁ _ hc₂)
  have hh := hc (circuit Q R) _ _ _ _ _ _ R.ver Q.ver hm₁ hm₂
    (enlarge hs (le_max_right P.D P'.D)) (enlarge hq (le_max_left P.D P'.D))
    _ _ (sub_nonneg.mpr Q.hor.le) (sub_nonneg.mpr R.hor.le) _ hi _ hj _ hz _ hu hf' hr'
  rw [normalized_fraction R.regular (hp.forward hx) hs R.ver hi hj,
    normalized_fraction Q.regular hy hq Q.ver hz hu,hp.absolute,hp.signed] at hh
  exact hh

end Flows.Anosov.Scales
