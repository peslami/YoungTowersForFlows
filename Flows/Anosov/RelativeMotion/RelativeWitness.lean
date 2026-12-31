module

public import Flows.Anosov.RelativeMotion.RelativeDiscount

/-! # Detection on reference arcs -/

@[expose] public section
open Set Filter Real Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {P : Parameters A} {δ x : ℝ}

/-- Reference arc.
Fix the stable label and the strong unstable height. -/
structure TestArc (P : Parameters A) where
  U : Passage.Box A
  chart : U ∈ P.s
  I : Set ℝ
  first : OrdConnected I
  inner : I ⊆ ball (0:ℝ) U.r
  a : ℝ
  b : ℝ
  length : a < b
  full : Icc a b ⊆ ball (0:ℝ) U.r
  J : Set ℝ
  second : OrdConnected J
  inside : J ⊆ Ioo a b
  y : ℝ
  label : y ∈ J
  s : ℝ
  height : ∀ x ∈ I, ((x,y),s + U.toWindow.heights.u x y) ∈ U.b.target
  W : ℝ → ℝ → ℝ
  profile : Limit P.s U I (Icc a b) y P.r P.D P.B P.q W

section
variable (R : TestArc P)

/-- Point of the reference arc.
Vary only the unstable coordinate. -/
def TestArc.point (x : ℝ) := A.act R.s (R.U.toWindow.heights.oU x R.y)

/-- Detection.
Require a nonzero test for two increasing subintervals. -/
def TestArc.detected (x : ℝ) (L : ℝ → ℝ → ℝ) :=
  ∃ c ∈ R.J, ∃ d ∈ R.J, c < d ∧ ∃ u ∈ R.J, ∃ t ∈ R.J, u < t ∧
    test (R.W x) L c d u t ≠ 0

/-- For Definition 13.4. Forward witness.
Require finite discounted integral and detection of the limit. -/
def TestArc.ForwardWitness (h : Reference A V) (δ x : ℝ) :=
  x ∈ R.I ∧ improper A (signed (divergence h) δ true) (R.point x) ≠ ∞ ∧
    ∃ L, PowerLimit (Icc R.a R.b) P.α
      (fun v z t => project (R.W x) R.a R.b ((A.coefficients R.U.b).time x (x+v)) z t / v)
      L ∧ R.detected x L

/-- Coordinate time.
Include the height and the time to the origin. -/
theorem TestArc.point_eq (x : ℝ) :
    R.point x = A.act (R.s + R.U.toWindow.heights.u x R.y) (disk R.U.b (x,R.y)) :=
  A.add _ _ _

/-- Invariance under projection.
The two-interval test removes the projection term. -/
theorem TestArc.detected_project (hx : x ∈ R.I) (L : ℝ → ℝ → ℝ) :
    R.detected x (project (R.W x) R.a R.b L) ↔ R.detected x L := by
  have hw := R.profile.weight ordConnected_Icc hx
  have hp (c) (hc : c ∈ R.J) (d) (hd : d ∈ R.J) (he : c < d) :
      ell (R.W x) c d ≠ 0 :=
    (hw.positive (Ioo_subset_Icc_self (R.inside hc))
      (Ioo_subset_Icc_self (R.inside hd)) he).ne'
  unfold detected test
  refine exists_congr fun c => and_congr_right fun hc =>
    exists_congr fun d => and_congr_right fun hd => and_congr_right fun he =>
    exists_congr fun u => and_congr_right fun hu =>
    exists_congr fun t => and_congr_right fun ht => and_congr_right fun hf => ?_
  rw [test_cancel (hp c hc d hd he) (hp u hu t ht hf)]

/-- Witness criterion.
Read the test directly on a known linear part. -/
theorem TestArc.witness_iff (h : Reference A V) (hx : x ∈ R.I)
    (hf : improper A (signed (divergence h) δ true) (R.point x) ≠ ∞)
    {L : ℝ → ℝ → ℝ}
    (hl : PowerLimit (Icc R.a R.b) P.α
      (fun v z t => project (R.W x) R.a R.b ((A.coefficients R.U.b).time x (x+v)) z t / v)
      (project (R.W x) R.a R.b L)) :
    R.ForwardWitness h δ x ↔ R.detected x L := by
  rw [← R.detected_project hx L]
  refine ⟨?_,fun ht => ⟨hx,hf,_,hl,ht⟩⟩
  rintro ⟨_,_,D,hd,c,hc,d,hd',he,u,hu,t,ht,hut,hn⟩
  have hj : R.J ⊆ Icc R.a R.b := R.inside.trans Ioo_subset_Icc_self
  have hw := R.profile.weight ordConnected_Icc hx
  have eq := tendsto_nhds_unique
    (hl.test_limit hw (hj hc) (hj hd') (hj hu) (hj ht) he hut)
    (hd.test_limit hw (hj hc) (hj hd') (hj hu) (hj ht) he hut)
  exact ⟨c,hc,d,hd',he,u,hu,t,ht,hut,eq.trans_ne hn⟩

end
end Flows.Anosov.Relative
