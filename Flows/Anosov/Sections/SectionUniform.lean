module

public import Flows.Anosov.Sections.SectionClockIdentities
public import Flows.Anosov.Sections.SectionObservations

/-! # Closed strips with common clocks and uniform estimates -/

@[expose] public section
open Set MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Flow M} {U : Passage.Box A}
    {μ : Measure M} [IsFiniteMeasure μ] {m : Measure (ℝ × ℝ)}
    {ε a d r T L : ℝ}

/-- Full first-return strips.
The inverse horizontal map and the vertical map are carried by
the same return branch. Its returns are first positive visits. -/
structure Flow.Strips (A : Flow M) (b : Chart M) (I J : Set ℝ)
    (m : Measure (ℝ × ℝ)) : Prop where
  countable : (A.returnStrips b I J).Countable
  disjoint : (A.returnStrips b I J).PairwiseDisjoint id
  cover : ∀ᵐ z ∂(m.restrict (I ×ˢ J)).fst, z ∈ ⋃₀ A.returnStrips b I J
  interval : ∀ {S}, A.ReturnBranch b I J S → ∃ l u : ℝ, l < u ∧ S = Icc l u
  onto : ∀ {S} (P : A.ReturnBranch b I J S), ∃ F : S ≃ₜ I, ∀ x : S, P.B (F x) = x.val

/-- Covering by full strips. -/
theorem Flow.TwoSided.strips {b : Chart M} {I J : Set ℝ} (h : A.TwoSided b I J ε)
    (he : I = Icc a d) (had : a < d) (hc : IsCompact J) (hj : J.Nonempty)
    (hb : A.Adapted b) (hi : Transverse.InBox μ b m)
    (hv : ∀ s, MeasurePreserving (A.act s) μ μ)
    (hr : 0 < r) (hu : (I ×ˢ J) ×ˢ Icc (0:ℝ) r ⊆ b.target)
    (ht : 0 < T) (hg : A.Excludes (disk b '' (I ×ˢ J)) T) :
    A.Strips b I J m := by
  subst I
  exact ⟨h.countable_strips had hj, h.disjoint_strips hj,
    h.cover had hc hb hi hv hr hu ht hg,
    fun P => P.closed_interval h had hj, fun P => P.homeomorphism h hj⟩

namespace Records.PlaqueDomain
variable (Q : PlaqueDomain U)

/-- Uniform first returns.
The stable clock is common to the whole family. The unstable
clock depends on the strip and the vertical coordinate. -/
structure UniformReturns (m : Measure (ℝ × ℝ)) (c ρ ζ K C : ℝ) : Prop where
  bounds : 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < ζ ∧ ζ ≤ 1 ∧ 0 < K ∧ 0 < C
  strips : A.Strips U.b Q.origins.I Q.origins.J m
  shift : ∀ u ∈ Q.origins.I ×ˢ Q.origins.J, ∀ v ∈ Q.origins.I ×ˢ Q.origins.J,
    |Q.origins.D u.1 u.2 - Q.origins.D v.1 v.2| ≤ K * dist u v ^ ζ
  clocks : ∀ {S} (P : A.ReturnBranch U.b Q.origins.I Q.origins.J S),
    Measurable (fun x : Q.origins.I => Q.origins.futureTime c x) ∧
    Measurable (fun y : Q.origins.J => Q.origins.pastTime c P y) ∧
    (∀ x ∈ Q.origins.I, ∀ z ∈ Q.origins.I, dist (P.B x) (P.B z) ≤ ρ * dist x z) ∧
    (∀ y ∈ Q.origins.J, ∀ v ∈ Q.origins.J, dist (P.Y y) (P.Y v) ≤ ρ * dist y v) ∧
    ∀ z ∈ Q.origins.I, ∀ y ∈ Q.origins.J,
      let s := Q.origins.futureTime c (P.B z)
      let u := Q.origins.pastTime c P y
      c < s ∧ c < u ∧
      A.act s (Q.origins.oS (P.B z) y) = Q.origins.oS z (P.Y y) ∧
      A.act u (Q.origins.oU (P.B z) y) = Q.origins.oU z (P.Y y) ∧
      s = u + Q.origins.D z (P.Y y) - Q.origins.D (P.B z) y
  observations : ∀ D : PartialReturn Q.origins.I, D.c = c →
    TimeEstimates A.borelFlow
      (fun p : Q.origins.I × Q.origins.J => Q.origins.oS p.1 p.2)
      (fun p : Q.origins.I × Q.origins.J => Q.origins.oU p.1 p.2)
      D ρ ζ C

/-- A common contraction factor.
Increase the two branch bounds to absorb the elapsed-time
rate. Restrict both Hölder estimates to the smaller exponent. -/
theorem uniform_returns (h : A.TwoSided U.b Q.origins.I Q.origins.J ε)
    (he : Q.origins.I = Icc a d) (had : a < d)
    (hi : Transverse.InBox μ U.b m) (hv : ∀ s, MeasurePreserving (A.act s) μ μ)
    (ht : 0 < T) (hg : A.Excludes (disk U.b '' (Q.origins.I ×ˢ Q.origins.J)) T)
    (hb : ∀ w ∈ Q.origins.I ×ˢ Q.origins.J,
      |Q.origins.s w.1 w.2| ≤ L ∧ |Q.origins.u w.1 w.2| ≤ L)
    (hl : 2*L < T)
    (hf : A.Shrinks U.b Q.origins.I Q.origins.J (1/2))
    (hk : A.backward.Shrinks (reverseBox U.b) Q.origins.J Q.origins.I (1/2))
    (hd : ∀ u ∈ Q.origins.I ×ˢ Q.origins.J, ∀ v ∈ Q.origins.I ×ˢ Q.origins.J,
      dist u v ≤ 1) :
    ∃ ρ ζ K C, Q.UniformReturns m (T-2*L) ρ ζ K C := by
  have hc := Q.first.prod Q.second
  obtain ⟨α,hα,hK⟩ := Heights.holder A
  obtain ⟨K,hK,H⟩ := hK Q.origins hc
  obtain ⟨C,c,hC,hc',hD⟩ := Q.time_estimates hb (by
    intro x z
    have hh := hd (x.val,Q.origins.d) ⟨x.property,Q.origins.hd⟩
      (z.val,Q.origins.d) ⟨z.property,Q.origins.hd⟩
    rw [Prod.dist_eq] at hh
    exact (le_max_left _ _).trans hh)
  let ρ := max (1/2 : ℝ) (exp (-c*(T-2*L)))
  have hr : 1/2 ≤ ρ := le_max_left _ _
  have he' : ρ < 1 := max_lt (by norm_num)
    (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hc') (sub_pos.mpr hl)))
  have hz := lt_min hα zero_lt_one
  have hu : (Q.origins.I ×ˢ Q.origins.J) ×ˢ Icc (0:ℝ) U.r ⊆ U.b.target := by
    intro w hw
    apply U.outer
    rw [Metric.mem_closedBall,Prod.dist_eq]
    refine max_le (Metric.mem_closedBall.mp (Q.pair_labels hw.1.1 hw.1.2)) ?_
    change dist w.2 (0:ℝ) ≤ _
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hw.2.1]
    linarith [hw.2.2, U.pos]
  have hj : Q.origins.J.Nonempty := ⟨_,Q.origins.hd⟩
  refine ⟨ρ,min α 1,K,C,⟨sub_pos.mpr hl,lt_of_lt_of_le (by norm_num) hr,he',hz,
    min_le_right _ _,hK,hC⟩,h.strips he had Q.second hj U.adapted hi hv U.pos hu ht hg,
    ?_,?_,?_⟩
  · intro u hu v hv
    by_cases e : u = v
    · subst v
      simp [Real.zero_rpow hz.ne']
    exact (H u hu v hv).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge (dist_pos.mpr e) (hd u hu v hv) (min_le_left _ _)) hK.le)
  · intro S P
    obtain ⟨h₁,h₂⟩ := Q.origins.clocks_measurable hc P (T-2*L)
    obtain ⟨h₃,h₄⟩ := P.contractions ⟨_,Q.origins.ha⟩ hj hf hk
    exact ⟨h₁,h₂,fun x hx z hz => (h₃ x hx z hz).trans (mul_le_mul_of_nonneg_right hr dist_nonneg),
      fun y hy v hv => (h₄ y hy v hv).trans (mul_le_mul_of_nonneg_right hr dist_nonneg),
      Q.origins.strip_returns P h hc hg hb hl⟩
  · intro D e
    exact hD D _ _ (by rw [e]; exact le_max_right _ _) hz (min_le_right _ _)

end Records.PlaqueDomain
end Flows.Anosov
