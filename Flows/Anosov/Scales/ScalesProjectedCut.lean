module

public import Flows.Anosov.Scales.ScalesChangeProfile

/-! # Restricting the projected test -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {R : TestArc P} {x ε : ℝ} {L : ℝ → ℝ → ℝ}

/-- Additivity of the limit.
Pass interval subdivision to the derivative. -/
theorem split_limit (hx : x ∈ R.I)
    (h : PowerLimit (Icc R.a R.b) P.α
      (fun v z t => Relative.project (R.W x) R.a R.b ((A.coefficients R.U.b).time x (x+v)) z t / v)
      L) :
    ∀ z ∈ Icc R.a R.b, ∀ y ∈ Icc R.a R.b, ∀ t ∈ Icc R.a R.b,
      L z t = L z y + L y t := by
  intro z hz y hy t ht
  have hw := R.profile.weight ordConnected_Icc hx
  have he : ell (R.W x) z y + ell (R.W x) y t = ell (R.W x) z t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hw.continuous.mono (hw.interval.uIcc_subset hz hy)).intervalIntegrable
      (hw.continuous.mono (hw.interval.uIcc_subset hy ht)).intervalIntegrable
  have hx' := inner_labels R.U (R.inner hx)
  have hr := R.full.trans (inner_labels R.U)
  have hs := sides R.U
  have hc : ∀ᶠ v in 𝓝[≠] (0:ℝ), x+v ∈ ball (0:ℝ) R.U.r := by
    have hg : Continuous (fun v : ℝ => x+v) := by fun_prop
    exact (hg.continuousAt.eventually
      (isOpen_ball.mem_nhds (show x+(0:ℝ) ∈ ball (0:ℝ) R.U.r by simpa using R.inner hx))
      ).filter_mono nhdsWithin_le_nhds
  apply tendsto_nhds_unique (h.eval hz ht)
  apply ((h.eval hz hy).add (h.eval hy ht)).congr'
  filter_upwards [hc] with v hv
  have hu := inner_labels R.U hv
  have hh := Circulation.Form.split_y (A.coefficients R.U.b) x (x+v) z t y
    (hs.vertical _ hx' _ (hr hz) _ (hr hy)) (hs.vertical _ hx' _ (hr hy) _ (hr ht))
    (hs.vertical _ hu _ (hr hz) _ (hr hy)) (hs.vertical _ hu _ (hr hy) _ (hr ht))
  dsimp only [Relative.project]
  rw [hh,← he]
  ring

/-- Room around both intervals.
Place the test strictly inside a slightly larger interval. -/
theorem Detects.enlarge {w : ℝ → ℝ} {p q a b : ℝ} (h : Detects w L (Icc p q))
    (hpq : p < q) (ha : a < p) (hb : q < b) (he : q-p < ε) :
    ∃ i j y : ℝ, y ∈ Ioo i j ∧ Icc i j ⊆ Icc a b ∧
      Icc i j ⊆ ball y ε ∧ Detects w L (Ioo i j) := by
  obtain ⟨i,hi,hi'⟩ := exists_between (max_lt ha (show p-ε < p by linarith))
  obtain ⟨j,hj,hj'⟩ := exists_between (lt_min hb (show q < p+ε by linarith))
  obtain ⟨hi,hi''⟩ := max_lt_iff.mp hi
  obtain ⟨hj',hj''⟩ := lt_min_iff.mp hj'
  refine ⟨i,j,p,⟨hi',hpq.trans hj⟩,Icc_subset_Icc hi.le hj'.le,?_,?_⟩
  · intro y hy
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hy.1,hy.2]
  have hs : Icc p q ⊆ Ioo i j := fun _ hx => ⟨hi'.trans_le hx.1,hx.2.trans_lt hj⟩
  obtain ⟨c,hc,d,hd,hcd,u,hu,t,ht,hut,hn⟩ := h
  exact ⟨c,hs hc,d,hs hd,hcd,u,hs hu,t,hs ht,hut,hn⟩

/-- Short detection.
Localize the test before choosing the new stable label. -/
theorem small_detection (hx : x ∈ R.I)
    (h : PowerLimit (Icc R.a R.b) P.α
      (fun v z t => Relative.project (R.W x) R.a R.b ((A.coefficients R.U.b).time x (x+v)) z t / v)
      L)
    (hd : R.detected x L) (he : 0 < ε) :
    ∃ i j y : ℝ, y ∈ Ioo i j ∧ Icc i j ⊆ Icc R.a R.b ∧
      Icc i j ⊆ ball y ε ∧ Detects (R.W x) L (Ioo i j) := by
  obtain ⟨c,hc,d,hd,hcd,u,hu,t,ht,hut,hn⟩ := hd
  let a := min c u
  let b := max d t
  have ha : R.a < a := lt_min (R.inside hc).1 (R.inside hu).1
  have hb : b < R.b := max_lt (R.inside hd).2 (R.inside ht).2
  have hs : Detects (R.W x) L (Icc a b) :=
    ⟨c,⟨min_le_left _ _,hcd.le.trans (le_max_left _ _)⟩,
      d,⟨(min_le_left _ _).trans hcd.le,le_max_left _ _⟩,hcd,
      u,⟨min_le_right _ _,hut.le.trans (le_max_right _ _)⟩,
      t,⟨(min_le_right _ _).trans hut.le,le_max_right _ _⟩,hut,hn⟩
  have hab : a < b := (min_le_left _ _).trans_lt (hcd.trans_le (le_max_left _ _))
  obtain ⟨p,q,hpq,hi,hε,hp⟩ := hs.localize (R.profile.weight ordConnected_Icc hx)
    (Icc_subset_Icc ha.le hb.le) hab (split_limit hx h) he
  exact hp.enlarge hpq (ha.trans_le (hi (left_mem_Icc.mpr hpq.le)).1)
    ((hi (right_mem_Icc.mpr hpq.le)).2.trans_lt hb) hε

end Flows.Anosov.Scales
