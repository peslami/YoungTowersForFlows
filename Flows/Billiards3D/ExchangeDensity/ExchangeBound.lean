import Flows.Billiards3D.ExchangeDensity.Supplies

/-! # A depth-independent density estimate for the two minimizing exchanges -/
open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {x : Positions} {i : ℤ} {n : ℕ} {α k : ℝ}

variable {e t C : ℝ}

/-- Geometric tests on the two original orbits. Neither exchanged segment
occurs in these tests. The parameter k is the margin at index zero. -/
structure PairGuards (n : ℕ) (w u : Orbit T) (e t α k : ℝ) : Prop where
  common : w.ball 0 = u.ball 0
  first : e ≤ w.cosine 0
  second : e ≤ u.cosine 0
  position : ‖w.q 0-u.q 0‖ ≤ t
  direction : ‖w.v 0-u.v 0‖ ≤ t
  past : Guarded w (-n) 0 α k
  future : Guarded w 0 n α k
  otherPast : Guarded u (-n) 0 α k
  otherFuture : Guarded u 0 n α k

theorem PairGuards.flip (h : PairGuards n w u e t α k) : PairGuards n u w e t α k :=
  ⟨h.common.symm,h.second,h.first,by rw [norm_sub_rev]; exact h.position,
    by rw [norm_sub_rev]; exact h.direction,h.otherPast,h.otherFuture,h.past,h.future⟩

/-- Both existence and the conclusion for every minimizing polygon are retained. -/
def Realized (n : ℕ) (w u : Orbit T) : Prop :=
  (∃ x, Minimizes n w u x) ∧
  ∀ x, Minimizes n w u x → Crossed (some n) w u (states T (some n) x)

theorem Realized.exists_crossed (h : Realized n w u) : ∃ p, Crossed (some n) w u p := by
  obtain ⟨x,hx⟩ := h.1
  exact ⟨_,h.2 x hx⟩

/-- Pointwise comparison in actual finite endpoint coordinates. -/
def ExchangeEstimate (T : Table) (e t α k C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ w u : Orbit T, PairGuards n w u e t α k →
    Realized n w u ∧ Realized n u w ∧
    ∀ p q : States, Crossed (some n) w u p → Crossed (some n) u w q →
      endDensity w n * endDensity u n ≤
        C * (segmentDensity T (splice w u) p n * segmentDensity T (splice u w) q n)

/-- Depth, orbit and word independent. Only the density coefficient follows
the choice of the chart scale h. -/
theorem uniform_density (hT : T.FiniteHorizon) {C₀ : ℝ}
    (he : 0 < e) (hc : 0 < C₀) :
    ∃ s : ℝ, 0 < s ∧ ∀ α : ℝ, 0 < α → 7*α/4 < s →
    ∃ K : ℝ, 1 ≤ K ∧ ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∃ C : ℝ, 0 < C ∧ ExchangeEstimate T e (C₀*h) α (K*h) C := by
  obtain ⟨d⟩ := Control.exists_of_incidence hT (Orbit.incidence hT)
  obtain ⟨B,hB,hstart⟩ := joined_estimates d he
  obtain ⟨_,_,hjoin⟩ := uniform_join d he hc
  refine ⟨speedRate d,speedRate_pos d,fun α ha hs => ?_⟩
  obtain ⟨K,hK,h₀,h₀p,hphys⟩ := hjoin α ha (by linarith only [hs,ha])
  refine ⟨K,hK,h₀,h₀p,fun h hh hsmall => ?_⟩
  have hk := mul_pos (zero_lt_one.trans_le hK) hh
  have hb := mul_pos (zero_lt_one.trans_le hB) (mul_pos hc hh)
  obtain ⟨c,hcp,hfloor⟩ := incidence_floor d hk ha
  let D := 3*exp (speedRate d)*(B*(C₀*h))
  have hD : 0 < D := mul_pos (mul_pos (by norm_num) (exp_pos _)) hb
  obtain ⟨C,hC,hr⟩ := segment_ratio hT d hcp hD ha hs
  refine ⟨C,hC,?_⟩
  intro n hn
  have half (w u : Orbit T) (g : PairGuards n w u e (C₀*h) α (K*h)) :
      Realized n w u ∧ ∀ p, Crossed (some n) w u p →
        BothInputs w u p n c D (speedRate d) α := by
    have each (x : Positions) (hx : Minimizes n w u x) :
        Crossed (some n) w u (states T (some n) x) ∧
        BothInputs w u (states T (some n) x) n c D (speedRate d) α := by
      have hj := hx.join hn g.common
      have hp := (hphys h hh hsmall n w u x hj g.first g.position g.direction
        g.past g.otherFuture).1
      obtain ⟨h₁,h₂,h₃⟩ := hstart n w u x _ hj g.first g.position g.direction
      exact matched_data d hfloor hj hp hk g.past g.otherFuture
        (speedRate_pos d) hb h₁ h₂ h₃
    obtain ⟨x,hx⟩ := minimizer_exists hn g.common
    exact ⟨⟨⟨x,hx⟩,fun y hy => (each y hy).1⟩,fun p hp =>
      (each x hx).2.transfer hT (each x hx).1 hp⟩
  intro w u g
  obtain ⟨hw,hw'⟩ := half w u g
  obtain ⟨hu,hu'⟩ := half u w g.flip
  exact ⟨hw,hu,fun p q hp hq => hr n hn w u p q hp hq (hw' p hp) (hu' q hq)⟩

theorem Swapped.as_crossed {v : Orbit T} (h : Swapped w u n v) (hn : 0 < n)
    (hc : w.ball 0 = u.ball 0) : Crossed (some n) w u v.col := by
  refine ⟨h.labels.segment,by intro m hm; cases hm; omega,hc,?_⟩
  intro m hm
  cases hm
  exact ⟨h.start,h.finish⟩

/-- Specialization to the density convention of the finite word integrals. -/
theorem ExchangeEstimate.regular (hT : T.FiniteHorizon)
    (h : ExchangeEstimate T e t α k C) (hn : 0 < n) (g : PairGuards n w u e t α k)
    (v y : Orbit T) (hv : Swapped w u n v) (hy : Swapped u w n y) :
    endDensity w n * endDensity u n ≤ C * (endDensity v n * endDensity y n) := by
  have hr := (h n hn w u g).2.2 _ _ (hv.as_crossed hn g.common)
    (hy.as_crossed hn g.common.symm)
  rwa [hv.labels.density_eq hT hn,hy.labels.density_eq hT hn] at hr

end Flows.Billiards3D.Section.Polygon
end
