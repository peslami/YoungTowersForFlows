module

public import Flows.Anosov.Sections.SectionUniform

/-! # Whole returns on small rectangles -/

@[expose] public section
open Set MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Flow M} {U : Passage.Box A}
    {μ : Measure M} [IsFiniteMeasure μ] {m : Measure (ℝ × ℝ)}
    {ε a d r T L : ℝ}

namespace Records
open Metric

/-- Diameter of the enclosing square. -/
theorem square_diameter (hr : r ≤ 1/4) {u v : ℝ × ℝ}
    (hu : u ∈ Icc (-2*r) (2*r) ×ˢ Icc (-2*r) (2*r))
    (hv : v ∈ Icc (-2*r) (2*r) ×ˢ Icc (-2*r) (2*r)) : dist u v ≤ 1 := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_le (abs_le.mpr (by constructor <;> linarith [hu.1.1,hu.1.2,hv.1.1,hv.1.2]))
    (abs_le.mpr (by constructor <;> linarith [hu.2.1,hu.2.2,hv.2.1,hv.2.2]))

/-- Lemma 16.2 (Whole returns).
Fix the nonperiodic center before choosing the scale. Every
rectangle at that scale satisfying the side exclusions has full
first-return strips with the two clocks and the three estimates. -/
theorem whole (U : Passage.Box A)
    (hp : ∀ t, 0 < t → A.act t (disk U.b 0) ≠ disk U.b 0)
    (hi : Transverse.InBox μ U.b m) (hv : ∀ s, MeasurePreserving (A.act s) μ μ) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r ≤ δ → ∀ l u d e : ℝ,
      let I := Icc l u
      let J := Icc d e
      let R := I ×ˢ J
      Icc (-r) r ×ˢ Icc (-r) r ⊆ R →
      R ⊆ Icc (-2*r) (2*r) ×ˢ Icc (-2*r) (2*r) →
      (∀ z ∈ frontier I ×ˢ J, ∀ t : ℝ, 0 < t → A.act t (disk U.b z) ∉ disk U.b '' R) →
      (∀ z ∈ I ×ˢ frontier J, ∀ t : ℝ, t < 0 → A.act t (disk U.b z) ∉ disk U.b '' R) →
      ∃ Q : PlaqueDomain U, Q.origins.I = I ∧ Q.origins.J = J ∧
        Q.origins.a = 0 ∧ Q.origins.d = 0 ∧ Q.origins.h = 0 ∧
        (∃ ε > 0, A.TwoSided U.b I J ε) ∧
        A.Excludes (disk U.b '' R) 3 ∧
        (∀ w ∈ R, |Q.origins.s w.1 w.2| ≤ 1 ∧ |Q.origins.u w.1 w.2| ≤ 1) ∧
        ∃ ρ ζ K C, Q.UniformReturns m 1 ρ ζ K C := by
  have h₀ : (0:Coordinates) ∈ U.b.target :=
    U.outer (mem_closedBall_self (by linarith [U.pos]))
  obtain ⟨ε,hε,a,ha,H⟩ := prescribed_returns U.adapted h₀ hp
    (show (0:ℝ) < 1/2 by norm_num) 3
  obtain ⟨D,b,hD,hb,H'⟩ := origin_bound U.adapted h₀
  have := U.pos
  refine ⟨min a (min b (min (1/D) (min (U.r/3) (1/4)))),by positivity,?_⟩
  intro r hr hδ l u d e I J R small big h₁ h₂
  simp only [le_min_iff] at hδ
  obtain ⟨hg,hf,hk,hs,ht⟩ := H r hr hδ.1 l u d e big h₁ h₂
  have hz : (0:ℝ) ∈ Icc (-r) r := ⟨by linarith,hr.le⟩
  have hz' : ((0,0):ℝ × ℝ) ∈ R := small ⟨hz,hz⟩
  have hball : Icc (-2*r) (2*r) ⊆ ball (0:ℝ) U.r := by
    intro x hx
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [hx.1,hx.2,hδ.2.2.2.1]
  let B : Heights A U.b :=
    ⟨U.adapted,I,J,ordConnected_Icc,ordConnected_Icc,
      fun z h => U.outer (by
        have h' := big h
        rw [mem_closedBall,Prod.dist_eq]
        exact max_le (by
          change dist z (0:ℝ × ℝ) ≤ _
          rw [Prod.dist_eq]
          exact max_le ((mem_ball.mp (hball h'.1)).le.trans (by linarith))
            ((mem_ball.mp (hball h'.2)).le.trans (by linarith)))
          (by change dist (0:ℝ) 0 ≤ _; rw [dist_self]; linarith)),
      0,0,0,hz'.1,hz'.2,h₀⟩
  let Q : PlaqueDomain U := ⟨B,fun x hx => hball (big (show (x,0) ∈ R from ⟨hx,hz'.2⟩)).1,
    fun y hy => hball (big (show (0,y) ∈ R from ⟨hz'.1,hy⟩)).2,isCompact_Icc,isCompact_Icc⟩
  have hb' : ∀ w ∈ R, |B.s w.1 w.2| ≤ 1 ∧ |B.u w.1 w.2| ≤ 1 := by
    intro w hw
    have hb'' := (H' r hr hδ.2.1 B rfl rfl rfl _ (big hw).1 _ (big hw).2).2
    have hd : D*r ≤ 1 := (mul_comm D r).le.trans ((le_div_iff₀ hD).mp hδ.2.2.1)
    exact ⟨hb''.1.trans hd,hb''.2.trans hd⟩
  have hlu : l < u := by
    have hl : l ≤ 0 := hz'.1.1
    exact lt_of_le_of_lt hl (hr.trans_le
      (small (show (r,0) ∈ Icc (-r) r ×ˢ Icc (-r) r from
        ⟨right_mem_Icc.mpr (by linarith),hz⟩)).1.2)
  refine ⟨Q,rfl,rfl,rfl,rfl,rfl,⟨ε,hε,B.target,hf,hk⟩,hg,hb',?_⟩
  have hm := Q.uniform_returns (ε := ε) ⟨B.target,hf,hk⟩ rfl hlu hi hv
    (by norm_num : (0:ℝ) < 3) hg hb' (by norm_num) hs ht
    (fun _ hx _ hy => square_diameter hδ.2.2.2.2 (big hx) (big hy))
  norm_num at hm
  exact hm

end Records
end Flows.Anosov
