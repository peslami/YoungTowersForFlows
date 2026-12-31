module

public import Flows.Anosov.Scales.ScalesPersistence
public import Flows.Anosov.Scales.ScalesMainTerm

/-! # Side fractions in paired bands -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n : ℕ} {l l' x y z u : ℝ}
    {Q : Band P n l} {R : Band P' n l'}

/-- Full fraction.
Normalize on the entire stable interval. -/
theorem Band.unit (Q : Band P n l) : Q.fraction Q.c Q.d = 1 := by
  have hc := left_mem_Icc.mpr Q.ver.le
  have hd := right_mem_Icc.mpr Q.ver.le
  have hw := Q.weight hc
  unfold fraction
  rw [← normalized_fraction Q.regular hc hw Q.ver hc hd,div_self (hw.positive hc hd Q.ver).ne']

/-- Subinterval fraction.
Express the absolute fraction as a ratio of image lengths. -/
theorem Band.subinterval (Q : Band P n l) (hy : y ∈ Icc Q.c Q.d)
    (hu : u ∈ Icc Q.c Q.d) :
    exp (-P.D) / exp P.D * (|u-y| / (Q.d-Q.c)) ≤ |Q.fraction y u| ∧
    |Q.fraction y u| =
      |coord Q.S.g n u - coord Q.S.g n y| / |coord Q.S.g n Q.d - coord Q.S.g n Q.c| := by
  have hw := Q.weight hy
  unfold fraction
  rw [← normalized_fraction Q.regular hy hw Q.ver hy hu]
  exact ⟨fraction_lower hw Q.ver hy hu, width_fraction Q.regular hy hw Q.ver hy hu⟩

/-- Additivity of the paired circuit.
Use both coordinate subdivision identities. -/
theorem Paired.additive (h : Paired Q R) :
    Additive (circuit Q R) (Icc R.c R.d) (Icc Q.c Q.d) := by
  have hs := sides Q.U
  have hx (i : ℝ) (hi : i ∈ Icc R.c R.d) : coord R.S.g n i ∈ labels Q.U :=
    (full_start (P := P) Q.track (Q.first.ge (h.initial hi)) Q.R.hy).1
  have hy (y : ℝ) (h₀ : y ∈ Icc Q.c Q.d) : y ∈ labels Q.U :=
    (full_start (P := P) Q.track Q.R.hx (Q.second h₀)).2
  constructor
  · intro i hi j hj k hk a ha b hb
    exact Circulation.Form.split_x _ _ _ _ _ _
      (hs.horizontal _ (hx i hi) _ (hx k hk) _ (hy a ha))
      (hs.horizontal _ (hx k hk) _ (hx j hj) _ (hy a ha))
      (hs.horizontal _ (hx i hi) _ (hx k hk) _ (hy b hb))
      (hs.horizontal _ (hx k hk) _ (hx j hj) _ (hy b hb))
  intro i hi j hj a ha b hb e he
  exact Circulation.Form.split_y _ _ _ _ _ _
    (hs.vertical _ (hx i hi) _ (hy a ha) _ (hy e he))
    (hs.vertical _ (hx i hi) _ (hy e he) _ (hy b hb))
    (hs.vertical _ (hx j hj) _ (hy a ha) _ (hy e he))
    (hs.vertical _ (hx j hj) _ (hy e he) _ (hy b hb))

/-- Short sides.
Bound the two short sides by hyperbolicity. -/
theorem Paired.short (h : Paired Q R) :
    Q.b-Q.a ≤ P'.L * exp (-P'.ν*n) ∧ R.b-R.a ≤ P.L * exp (-P.ν*n) := by
  have hf := (P.widths Q.U n Q.R Q.S Q.track n le_rfl).2 _ (Q.second
    (right_mem_Icc.mpr Q.ver.le)) _ (Q.second (left_mem_Icc.mpr Q.ver.le))
  have hr := (P'.widths R.U n R.R R.S R.track n le_rfl).2 _ (R.second
    (right_mem_Icc.mpr R.ver.le)) _ (R.second (left_mem_Icc.mpr R.ver.le))
  rw [Real.dist_eq,h.widths.2] at hf
  rw [Real.dist_eq,h.widths.1] at hr
  exact ⟨hr,hf⟩

/-- Retained fraction.
Control the part retained on a sufficiently long subinterval. -/
theorem Paired.retained (h : Paired Q R) {m : ℝ} (_hm : 0 < m)
    (hy : y ∈ Icc Q.c Q.d) (hu : u ∈ Icc Q.c Q.d) (hs : m ≤ u-y) :
    let a := exp (-P.D)/exp P.D * (m/4)
    a ≤ |Q.fraction y u| ∧ a * (R.b-R.a) ≤ |coord Q.S.g n u - coord Q.S.g n y| := by
  have h₀ := Q.stable_diameter (left_mem_Icc.mpr Q.ver.le) (right_mem_Icc.mpr Q.ver.le)
  rw [abs_of_pos (sub_pos.mpr Q.ver)] at h₀
  have ht : m/4 ≤ |u-y| / (Q.d-Q.c) :=
    div_le_div₀ (abs_nonneg _) (hs.trans (le_abs_self _)) (sub_pos.mpr Q.ver) h₀
  obtain ⟨hl,he⟩ := Q.subinterval hy hu
  have hk := (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ exp (-P.D) / exp P.D by positivity)).trans hl
  rw [h.widths.2] at he
  exact ⟨hk,(le_div_iff₀ (sub_pos.mpr R.hor)).mp (hk.trans_eq he)⟩

open Filter Topology in
/-- Uniform shortening.
Choose one duration for both small-width requirements. -/
theorem short_both (P : Parameters A) (P' : Parameters A.backward) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Band P n l) (R : Band P' n l'), Paired Q R →
      Q.b-Q.a < a ∧ R.b-R.a < b := by
  have limit (C ν : ℝ) (hν : 0 < ν) : Tendsto (fun n : ℕ => C * exp (-ν*n)) atTop (𝓝 0) := by
    have ht := tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hν)
    simpa only [Function.comp_def,neg_mul,mul_zero] using ht.const_mul C
  filter_upwards [(limit P'.L P'.ν P'.rate).eventually (gt_mem_nhds ha),
    (limit P.L P.ν P.rate).eventually (gt_mem_nhds hb)] with n hf hg
  intro Q R h
  exact ⟨h.short.1.trans_lt hf,h.short.2.trans_lt hg⟩

end Flows.Anosov.Scales
