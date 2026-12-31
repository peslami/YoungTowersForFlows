module

public import Flows.Anosov.RelativeMotion.RelativeTailControl
public import Flows.Anosov.RelativeMotion.RelativeTerminalPoint
public import Flows.Anosov.Visits.VisitsDivergenceHolder

/-! # Approximation by points of finite discounted integral -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Relative
open Passage Scales Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {V : Volume M} {n : ℕ} {l δ : ℝ}

/-- Control of a nearby label.
Require finiteness and a common tail bound from every earlier index. -/
def TestArc.control (R : TestArc P) (h : Reference A V) (δ x u K : ℝ) (m : ℕ) :=
  u ∈ R.I ∧ improper A (signed (divergence h) δ true) (R.point u) ≠ ∞ ∧
  ∀ j ≤ m, (∑' i : ℕ, P.q^(i+j) * h.jac (↑(i+j:ℕ)) (R.point u)) ≤
    K * ∑' i : ℕ, P.q^(i+j) * h.jac (↑(i+j:ℕ)) (R.point x)

/-- Terminal comparison.
Combine tracked distortion with the terminal series bound. -/
theorem TestArc.control_at (R : TestArc P) (h : Reference A V)
    (hd : ∀ x, DifferentiableAt ℝ (fun t => log (h.jac t x)) 0)
    (hc : Continuous (divergence h)) (hq : P.q ≤ exp (-δ))
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ K > 0, ∀ x ∈ R.I, Summable (fun i : ℕ => P.q^i * h.jac i (R.point x)) →
      ∀ n (S : Itinerary A n) (D : Slice R.U n P.r), D.Tracks P.s S →
      x ∈ D.I → R.y ∈ D.J → ∀ u ∈ D.I, u ∈ R.I →
      improper A (signed (divergence h) δ true) (A.act n (R.point u)) ≤ ENNReal.ofReal C →
      R.control h δ x u K n := by
  obtain ⟨L,hL,hj⟩ := P.tracked_jac h (|R.s|+2)
  obtain ⟨B,hB,hb⟩ := terminal_series h hd hc δ C hC
  refine ⟨L+B*L,by positivity,?_⟩
  intro x hx hs n S D ht hx' hy u hu hu' hf
  obtain ⟨hi,he⟩ := hb (R.point u) n hf
  have ha (z) (hz : z ∈ R.I) : |R.s + R.U.toWindow.heights.u z R.y| ≤ |R.s|+2 :=
    (abs_add_le _ _).trans (add_le_add le_rfl (arc_height (U := R.U) (R.inner hz)
      (R.full (Ioo_subset_Icc_self (R.inside R.label)))).le)
  have hg (i : ℕ) (hi : i ≤ n) : P.q^i * h.jac i (R.point u) ≤
      L * (P.q^i * h.jac i (R.point x)) := by
    rw [R.point_eq,R.point_eq,mul_left_comm L]
    exact mul_le_mul_of_nonneg_left (hj _ n D S ht u hu x hx' R.y hy R.y hy _
      (ha u hu') _ (ha x hx) i hi) (pow_nonneg P.positive.le i)
  refine ⟨hu',hi,?_⟩
  intro j hj'
  refine split_tail ((jac_growth h hd hc hi).2 P.q ⟨P.positive.le,hq⟩) hs
    (fun i => mul_nonneg (pow_nonneg P.positive.le i) (h.jac_pos _ _).le)
    hL.le (mul_nonneg hB hL.le) (fun i hh => hg i (le_of_lt hh)) ?_ hj'
  rw [mul_assoc B]
  exact (he P.q ⟨P.positive.le,hq⟩).trans (mul_le_mul_of_nonneg_left (hg n le_rfl) hB)

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]

/-- Nearby controlled labels.
Select a terminal point on a sufficiently narrow band. -/
theorem TestArc.control_near {R : TestArc P} {x G : ℝ} {T : Chain A}
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ)
    (hμ : μ univ = 1) (h : Reference A V)
    (hd : ∀ b : Flow.Chart M, Flow.Normal.Smooth b →
      ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hq : P.q ≤ exp (-δ)) (hn : (∫ p, signed (divergence h) δ true p ∂μ) < 0)
    (hl : 0 < l) (hx : R.AtLabel h x G l T) (hi : x ∈ interior R.I) :
    ∃ K > 0, ∀ m : ℕ, ∀ N ∈ 𝓝 x, ∃ u ∈ N, R.control h δ x u K m := by
  obtain ⟨ha,H,hH⟩ := divergence_holder h hd
  obtain ⟨C,hC,ht⟩ := terminal_point B hp he hμ zero_lt_one
    (signed_holder hH δ true) hn hl |R.s|
  obtain ⟨K,hK,hk⟩ := R.control_at h ha (hH.continuous zero_lt_one) hq C hC.le
  refine ⟨K,hK,?_⟩
  intro m N hN
  obtain ⟨d,hd',hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hN (mem_interior_iff_mem_nhds.mp hi))
  have hv : ∀ᶠ v in 𝓝[≠] (0:ℝ), x+v ∈ ball x d := by
    have hz := (continuous_const (y := x)).add continuous_id
    exact (hz.continuousWithinAt (x := (0:ℝ))).eventually
      (isOpen_ball.eventually_mem (by simpa using mem_ball_self (x := x) hd'))
  obtain ⟨v,⟨n,hm,D,hD,hI,hJ,a,b,hab,_,hw⟩,hv'⟩ := ((hx.data.stops m).and hv).exists
  have hui : D.I ⊆ N ∩ R.I :=
    hI.le.trans (((convex_iff_ordConnected.mp (convex_ball _ _)).uIcc_subset
      (mem_ball_self hd') hv').trans hs)
  let Q : Band P n l :=
    ⟨R.U,D,T.cut n,hD,a,b,R.a,R.b,hw.order,R.length,hab,hJ.ge,
      fun _ hu => R.inner (hui (hw.inside hu)).2,R.full,hw.final⟩
  have ho : OrdConnected D.J := by rw [hJ]; exact ordConnected_Icc
  have hy := Ioo_subset_Icc_self (R.inside R.label)
  obtain ⟨u,hu,hf⟩ := ht n Q ho R.y hy
  have hu' := hw.inside hu
  have hu'' := hui hu'
  have hg := hk x hx.inside hx.summable n (T.cut n) D hD (hI.ge left_mem_uIcc)
    (hJ.ge hy) u hu' hu''.2 (hf R.s le_rfl)
  exact ⟨u,hu''.1,hg.1,hg.2.1,fun j hj => hg.2.2 j (hj.trans hm.le)⟩

end Flows.Anosov.Relative
