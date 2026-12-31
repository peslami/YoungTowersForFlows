module

public import Flows.Anosov.Scales.ScalesChoose

/-! # Large circuits on a product of four intervals -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n : ℕ} {l l' x y z u : ℝ}
    {Q : Band P n l} {R : Band P' n l'}


variable {V : Volume M} {B δ T : ℝ}

/-- Detection.
Require a circuit comparable to the initial unstable width. -/
def Band.detects (Q : Band P n l) (α p q : ℝ) (I : Set ℝ) :=
  ∃ y ∈ I, ∃ u ∈ I, α*|q-p| ≤ |(A.coefficients Q.U.b).time p q y u|

/-- Two directions of detection.
Use tests near both ends of the paired passage. -/
theorem Paired.two_tests (h : Paired Q R) {m a b p q : ℝ}
    (hm : 0 < m) (hb : 0 < b)
    (hp : p ∈ Icc Q.c Q.d) (hq : q ∈ Icc Q.c Q.d) (hs : m ≤ q-p)
    (hf : Q.detects a Q.a Q.b (Icc p q))
    (hr : R.detects b (coord Q.S.g n p) (coord Q.S.g n q) (Icc R.c R.d)) :
    let d := exp (-P.D)/exp P.D * (m/4)
    (∃ y ∈ Icc p q, ∃ u ∈ Icc p q, a*(Q.b-Q.a) ≤ |circuit Q R R.c R.d y u|) ∧
    ∃ i ∈ Icc R.c R.d, ∃ j ∈ Icc R.c R.d, b*d*(R.b-R.a) ≤ |circuit Q R i j p q| := by
  obtain ⟨y,hy,u,hu,hf⟩ := hf
  obtain ⟨i,hi,j,hj,hr⟩ := hr
  refine ⟨⟨y,hy,u,hu,?_⟩,i,hi,j,hj,?_⟩
  · rw [h.forward_value]
    rwa [abs_of_pos (sub_pos.mpr Q.hor)] at hf
  rw [mul_assoc]
  rw [h.read hi hj hp hq] at hr
  exact (mul_le_mul_of_nonneg_left (h.retained hm hp hq hs).2 hb.le).trans hr

open Filter in
/-- Persistence on four intervals.
Select a large circuit and vary all four endpoints by a fixed amount. -/
theorem large (P : Parameters A) (P' : Parameters A.backward) (h : Reference A V)
    (T : ℝ) (hl : 0 < l) (hl' : 0 < l') (hB : 0 ≤ B)
    (he : P.q * exp (2*δ) < 1) (he' : P'.q * exp (2*δ) < 1)
    {a b m ε ε' : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hε : 0 < ε) (hε' : 0 < ε') :
    ∃ c > 0, ∃ r > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (Q : Band P n l) (R : Band P' n l'), Paired Q R → Q.bothEnds h B δ T →
      ∀ p ∈ Icc Q.c Q.d, ∀ q ∈ Icc Q.c Q.d, m ≤ q-p →
      (Q.b-Q.a < ε → Q.detects a Q.a Q.b (Icc p q)) →
      (|coord Q.S.g n q - coord Q.S.g n p| < ε' →
        R.detects b (coord Q.S.g n p) (coord Q.S.g n q) (Icc R.c R.d)) →
      ∃ i j k t : ℝ,
        Icc i (i+r) ⊆ Icc R.c R.d ∧ Icc j (j+r) ⊆ Icc R.c R.d ∧
        Icc k (k+r) ⊆ Icc p q ∧ Icc t (t+r) ⊆ Icc p q ∧
        ∀ v ∈ Icc i (i+r), ∀ w ∈ Icc j (j+r), ∀ y ∈ Icc k (k+r), ∀ u ∈ Icc t (t+r),
          c*scale (Q.b-Q.a) (R.b-R.a) Q.whole ≤ |circuit Q R v w y u| := by
  obtain ⟨C,hC,hproj⟩ := main_term P P' h T hl hl' hB he he'
  let d := exp (-P.D)/exp P.D * (m/4)
  have hd : 0 < d := by positivity
  have hη := lt_min P.interval P'.interval
  have hη' : min P.α P'.α ≤ 1 := (min_le_left _ _).trans (P.smaller.trans P.unit).le
  obtain ⟨c,hc,choose⟩ := choose_three ha (mul_pos hb hd) hd (16*C)
  obtain ⟨r,hr,hpersist⟩ := four_intervals (H := 4) (lt_min hl hm) hC.le hη hc
  refine ⟨c/2,by positivity,r,hr,?_⟩
  filter_upwards [short_both (l := l) (l' := l') P P' hε hε'] with n ht
  intro Q R hg hg' p hp q hq hs hf hr'
  obtain ⟨h₁,h₂⟩ := ht Q R hg
  have hs' : |coord Q.S.g n q - coord Q.S.g n p| < ε' :=
    lt_of_le_of_lt (abs_le.mpr ⟨by linarith [(hg.terminal hp).2,(hg.terminal hq).1],
      sub_le_sub (hg.terminal hq).2 (hg.terminal hp).1⟩) h₂
  obtain ⟨⟨y,hy,u,hu,hw⟩,i,hi,j,hj,hv⟩ :=
    hg.two_tests hm hb hp hq hs (hf h₁) (hr' hs')
  have ha' := left_mem_Icc.mpr R.ver.le
  have hb' := right_mem_Icc.mpr R.ver.le
  have hp' := left_mem_Icc.mpr (hm.le.trans hs |> sub_nonneg.mp)
  have hq' := right_mem_Icc.mpr (hm.le.trans hs |> sub_nonneg.mp)
  have hW := sub_nonneg.mpr Q.hor.le
  have hS := sub_nonneg.mpr R.hor.le
  have hh := hproj n Q R hg hg'
  have hm' := (hh _ ha' _ hb' _ hp _ hq).1
  rw [R.unit,one_mul] at hm'
  have h₃ : |orientation Q R * Q.whole| = |Q.whole| := by
    simpa only [Band.whole,hg.signed] using hg.absolute
  have hc' := projected_lower (hg.retained hm hp hq hs).1 h₃
    (R.power hη hη' ha' hb') (Q.power hη hη' hp hq)
    (rpow_nonneg (abs_nonneg _) _) hC.le hW hS hm'
  have ht₁ := R.power hη hη' ha' hb'
  have ht₂ := Q.power hη hη' hp hq
  rw [abs_of_pos (sub_pos.mpr R.ver)] at ht₁
  rw [abs_of_pos (hm.trans_le hs)] at ht₂
  have hsub := Icc_subset_Icc hp.1 hq.2
  have hlarge := hpersist R.c R.d p q ((min_le_left _ _).trans hg.cutoffs.1)
    ((min_le_right _ _).trans hs) ht₁ ht₂ _ (hg.additive.restrict hsub)
    (scale (Q.b-Q.a) (R.b-R.a) Q.whole) (by unfold scale; positivity)
    (fun v hv w hw z hz t ht => (hh v hv w hw z (hsub hz) t (hsub ht)).2)
  simp only [div_mul_eq_mul_div]
  rcases choose _ _ _ _ _ _ hW hS hw hv hc' with H|H|H
  · exact hlarge _ ha' _ hb' _ hy _ hu H
  · exact hlarge _ hi _ hj _ hp' _ hq' H
  exact hlarge _ ha' _ hb' _ hp' _ hq' H

end Flows.Anosov.Scales
