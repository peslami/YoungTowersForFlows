module

public import Flows.Anosov.Equilibrium.GibbsEntropyProjection

/-! # The upper Gibbs estimate on a fixed box -/

@[expose] public section
open Set Metric MeasureTheory Real Flows.Framework Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flows.Anosov.Flow LeafDistance Relative Transverse Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ}
variable [MeasurableSpace M] {μ : Measure M} {U : Passage.Box A}
    {F : PlaqueFamily A φ P} {D : LeafDistance A ℝ F.a} {z : M} {f : ℝ → ℝ}

/-- The upper estimate in one neighborhood.
Each orbit segment in the set projects onto an orbit segment starting
on the central unstable arc. The projected set is contained in a
single terminal ball on that arc. -/
theorem PlaqueProduct.gibbs (B : PlaqueProduct μ U)
    (hz : z ∈ U.b.source) (he : U.b z = 0)
    (hφ : HolderControl φ α K) (ha : 0 < α)
    (hD : D ∈ F.C) (hline : D.UnitLine)
    (hf : ContinuousOn f (labels U))
    (hp : ∀ u ∈ labels U, D.point (f u) = (outer_origin U).oU u 0)
    (hm : B.first = projected f (labels U) (D.leafMeasure F.ha φ P F.r)) :
    ∃ W : Set M, IsOpen W ∧ z ∈ W ∧ ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ n : ℕ, 0 < n → ∀ E ⊆ W, MeasurableSet E → ∀ x ∈ E,
        (∀ y ∈ E, ∀ t ∈ Icc (0:ℝ) n, dist (A.act t x) (A.act t y) < r) →
        μ.real E ≤ C * exp (A.logCost φ P n x) := by
  obtain ⟨l,L,hl⟩ := hline.first_chart hf hp
  obtain ⟨C,hC,hb⟩ := B.arc_bound hl hm
  obtain ⟨δ,r,hδ,hr,hd⟩ := terminal_scale A F.a
  obtain ⟨J,hJ,hj⟩ := F.terminal hφ ha
  obtain ⟨W,ho,hz',hs,hg,T,ht⟩ :=
    projection_near hz he hf hp hφ ha P (show 0 < r/3 by positivity) hδ
  let g := fun x => f (U.b x).1.1
  refine ⟨W,ho,hz',r/3,C*J*exp T,by positivity,by positivity,?_⟩
  intro n hn E hE _ x hx horbit
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  obtain ⟨Z,hZ,hball,hcost⟩ := hj D hD n hn' (g x)
  have hfit (y) (hy : y ∈ E) : g y ∈ Z := by
    apply hball
    apply hd D hline n hn _ _ (hg x (hE hx) y (hE hy))
    intro t hu
    have h₁ := (ht x (hE hx) t hu.1).1
    have h₂ := (ht y (hE hy) t hu.1).1
    have h₃ := horbit y hy t hu
    let u := A.act t (D.point (g x))
    let v := A.act t (D.point (g y))
    change dist u v < r
    change dist u (A.act t x) < r/3 at h₁
    change dist v (A.act t y) < r/3 at h₂
    linarith only [h₁,h₂,h₃,dist_triangle u (A.act t x) v,
      dist_triangle_right (A.act t x) v (A.act t y)]
  have hm' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost
  rw [ENNReal.toReal_ofReal (by positivity)] at hm'
  have hu := (hb E (hE.trans hs) Z hZ (hcost.trans_lt ENNReal.ofReal_lt_top).ne hfit).trans
    (mul_le_mul_of_nonneg_left hm' hC.le)
  refine hu.trans ?_
  have hv := exp_le_exp.mpr (ht x (hE hx) n hn').2
  rw [exp_add] at hv
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hJ.le) hC.le).trans_eq (by ring)

end Flows.Anosov.Equilibrium
