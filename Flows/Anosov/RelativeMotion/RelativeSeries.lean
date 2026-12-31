module

public import Flows.Anosov.RelativeMotion.RelativePrefix
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Series in the vertical component of the derivative -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {P : Parameters A} {x y l G : ℝ} {T : Chain A}
    {J : Set ℝ} {w : ℝ → ℝ} {j : ℕ → ℝ}

/-- Data at a fixed unstable label.
Require stopped passages and estimates with a common reference Jacobian. -/
structure ChainData (P : Parameters A) (U : Box A) (T : Chain A) (x y : ℝ)
    (J : Set ℝ) (w : ℝ → ℝ) (j : ℕ → ℝ) (G l : ℝ) : Prop where
  stops : Stops P U T x J l
  stable : y ∈ J
  compact : IsCompact J
  continuous : ContinuousOn w J
  reference : ∀ n (R : Slice U n P.r), R.Tracks P.s (T.cut n) → x ∈ R.I → J ⊆ R.J →
    AtReference P R (T.cut n) x y J w j G

/-- Vertical series.
Sum the adjusted mixed derivatives at all depths. -/
def Chain.series (T : Chain A) (w : ℝ → ℝ) (x y z : ℝ) :=
  ∑' i, T.adjusted w y i x z

/-- Individual term bound.
Use the one-flight estimate at a sufficiently late stopping time. -/
theorem ChainData.term_bound (h : ChainData P U T x y J w j G l) (i : ℕ) (z : ℝ) (hz : z ∈ J) :
    ‖T.adjusted w y i x z‖ ≤ P.termBound G * (P.q^i * j i) := by
  obtain ⟨_,n,hi,R,hS,hI,hJ,_⟩ := (h.stops i).exists
  have hx : x ∈ R.I := hI.ge left_mem_uIcc
  have ha := h.reference n R hS hx hJ.ge
  unfold Chain.adjusted
  rw [T.prefix 0 n i,Real.norm_eq_abs,← mul_assoc]
  exact (ha.one_flight hi hx hz).2.2

/-- Uniform series convergence.
Use summability of the discounted Jacobians. -/
theorem ChainData.series_limit (h : ChainData P U T x y J w j G l)
    (hs : Summable (fun i => P.q^i * j i)) :
    TendstoUniformlyOn (fun m z => T.block w y m (x,z)) (T.series w x y) atTop J ∧
      ContinuousOn (T.series w x y) J := by
  have ht : TendstoUniformlyOn (fun m z => T.block w y m (x,z)) (T.series w x y) atTop J :=
    tendstoUniformlyOn_tsum_nat (f := fun i z => T.adjusted w y i x z)
      (hs.mul_left (P.termBound G)) h.term_bound
  refine ⟨ht,ht.continuousOn (Frequently.of_forall ?_)⟩
  intro m
  obtain ⟨a,ha,hc⟩ := h.stops.near h.continuous h.stable h.compact m
  have hx : x ∈ Icc (x-a) (x+a) := ⟨by linarith,by linarith⟩
  have hm : MapsTo (fun z => (x,z)) J (Icc (x-a) (x+a) ×ˢ J) := fun _ hz => ⟨hx,hz⟩
  exact hc.comp (continuousOn_const.prodMk continuousOn_id) hm

end Flows.Anosov.Relative
