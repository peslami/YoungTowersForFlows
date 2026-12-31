module

public import Flows.Anosov.Equilibrium.GibbsUniqueBox

/-! # A lower bound on orbit balls near a chart center -/

@[expose] public section
open Set Metric MeasureTheory Real Flows.Framework Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flows.Anosov.Flow LeafDistance Relative Transverse Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ}
variable {F : PlaqueFamily A φ P} {D : LeafDistance A ℝ F.a} {r : ℝ}

/-- Control before the terminal time.
An upper bound on the terminal distance also bounds all earlier distances. -/
theorem earlier_distance {a : ℝ} {E : LeafDistance A ℝ a} {s t x y : ℝ}
    (ha : 0 < a) (hst : s ≤ t) (h : E.d t x y < r) : E.d s x y < r := by
  refine (E.contract s t hst x y).trans_lt (lt_of_le_of_lt ?_ h)
  have he : exp (-a*(t-s)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sub_nonneg.mpr hst))
  exact mul_le_of_le_one_left (dist_nonneg.trans (E.ambient t x y)) he

variable [MeasurableSpace M] {μ : Measure M} {U : Passage.Box A} {z : M} {f : ℝ → ℝ}

/-- Lower mass near the chart center.
Project along the weak stable plaque. Apply the cost comparison to
the negative potential so that the projected cost is bounded below. -/
theorem PlaqueProduct.gibbs_lower [IsFiniteMeasure μ] (B : PlaqueProduct μ U)
    (hz : z ∈ U.b.source) (he : U.b z = 0)
    (hφ : HolderControl φ α K) (ha : 0 < α) (hD : D ∈ F.C) (hl : D.UnitLine)
    (hf : ContinuousOn f (labels U))
    (hp : ∀ u ∈ labels U, D.point (f u) = (outer_origin U).oU u 0)
    (hm : B.first = projected f (labels U) (D.leafMeasure F.ha φ P F.r)) (hr : 0 < r) :
    ∃ V : Set M, IsOpen V ∧ z ∈ V ∧ ∃ C > 0, ∀ n : ℕ, 0 < n → ∀ x ∈ V,
      C * exp (A.logCost φ P n x) ≤ μ.real (A.orbitBall n r x) := by
  have hneg : HolderControl (fun x => -φ x) α K := by
    refine ⟨hφ.nonneg,fun x => by simpa using hφ.bound x,fun x y => ?_⟩
    rw [neg_sub_neg, norm_sub_rev]
    exact hφ.variation x y
  have hcost (x : M) (t : ℝ) : A.logCost (fun x => -φ x) (-P) t x = -A.logCost φ P t x := by
    unfold logCost Visits.total
    rw [intervalIntegral.integral_neg]
    ring
  let g := fun x => f (U.b x).1.1
  obtain ⟨W,ho,hw,_,_,T,hT⟩ := projection_near hz he hf hp hneg ha (-P)
    (show 0 < r/3 by positivity) one_pos
  obtain ⟨l,L,hf'⟩ := hl.first_chart hf hp
  obtain ⟨d,C,hd,hC,h⟩ := B.arc_lower hf' hm hz he ho hw
  have hg : Tendsto g (𝓝 z) (𝓝 (f 0)) := by
    have hg' : Tendsto g (𝓝 z) (𝓝 (g z)) := (center_limits hz he hf hp).2.2.1
    rwa [show g z = f 0 by simp [g,he]] at hg'
  obtain ⟨V,hV,hv,hz'⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hw) (hg (ball_mem_nhds _ (half_pos hd))))
  let R := min (r/3) (d/2)
  obtain ⟨H,hH,h'⟩ := F.terminal_lower hφ ha (show 0 < R by unfold R; positivity)
  refine ⟨V,hv,hz',C * H * exp (-T),by positivity,?_⟩
  intro n _ x hx
  have hn := Nat.cast_nonneg (α := ℝ) n
  obtain ⟨Z,hm',hZ,hμ⟩ := h' D hD n hn (g x)
  have hi : Z ⊆ ball (f 0) d := by
    intro y hy
    have hy' := earlier_distance F.ha hn (hZ y hy)
    rw [D.initial,dist_comm] at hy'
    exact mem_ball.mpr ((dist_triangle _ (g x) _).trans_lt
      (by linarith only [(lt_min_iff.mp hy').2,
        show dist (g x) (f 0) < d/2 from (hV hx).2]))
  obtain ⟨hfin,hb⟩ := h Z hm' hi
  have hb' := ENNReal.toReal_mono hfin hμ
  rw [ENNReal.toReal_ofReal (by positivity)] at hb'
  refine le_trans ?_ (hb (A.orbitBall n r x) ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hb' hC.le)
    have ht := (hT x (hV hx).1 n hn).2
    rw [hcost,hcost] at ht
    rw [mul_assoc (C*H),← exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by unfold g; linarith only [ht])) (by positivity)
  intro y hy hgy k hk
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk.le
  have hx' := (hT x (hV hx).1 k (by positivity)).1
  have hy' := (hT y hy k (by positivity)).1
  have hu := (D.ambient k _ _).trans_lt (earlier_distance F.ha hk' (hZ _ hgy))
  rw [dist_comm] at hx'
  exact (dist_triangle4 _ (A.act k (D.point (g x))) (A.act k (D.point (g y))) _).trans_lt
    (by unfold g at *; linarith only [hx',hy',(lt_min_iff.mp hu).1])

end Flows.Anosov.Equilibrium
