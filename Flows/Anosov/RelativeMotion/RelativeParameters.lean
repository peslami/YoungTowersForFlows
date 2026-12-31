module

public import Flows.Anosov.RelativeMotion.RelativeHorizontalAverage

/-! # Common atlas and exponents for projection -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]

/-- Geometric data.
Collect the simultaneous distortion, contraction and coefficient bounds. -/
structure Parameters (A : Flow M) where
  s : Finset (Box A)
  r : ℝ
  δ : ℝ
  D : ℝ
  B : ℝ
  q : ℝ
  η : ℝ
  α : ℝ
  C : ℝ
  L : ℝ
  ν : ℝ
  H : ℝ
  m : ℝ
  K : ℝ
  nonempty : s.Nonempty
  cover : ∀ p : M, ∃ U ∈ s, p ∈ U.core
  radius : 0 < r
  short : 0 < δ
  bound : 0 ≤ D
  error : 0 ≤ B
  positive : 0 < q
  decay : q < 1
  exponent : 0 < η
  interval : 0 < α
  smaller : α < η
  unit : η < 1
  constant : 0 < C
  length : 0 ≤ L
  rate : 0 < ν
  first : exp (-ν*η) ≤ q
  second : exp (-ν*α) ≤ q
  mixed : 0 ≤ H
  lower : 0 < m
  upper : 0 ≤ K
  signed : Coefficients s α C
  double : Coefficients s (2*α) C
  estimates : ∀ U ∈ s, ∀ V ∈ s, ∀ a, Estimate η m K U V a
  times : ∀ n (S : Itinerary A n), (∀ j ≤ n, S.W j ∈ s) →
    ∀ i < n, TimeEstimate η H (S.a i) (S.realized i)
  widths : ∀ U : Box A, ∀ n (R : Slice U n r), ∀ S : Itinerary A n, R.Tracks s S → ∀ i ≤ n,
    (∀ x ∈ R.I, ∀ u ∈ R.I,
      dist (coord S.f i x) (coord S.f i u) ≤ L * exp (-ν*((n-i:ℕ):ℝ))) ∧
    (∀ y ∈ R.J, ∀ v ∈ R.J, dist (coord S.g i y) (coord S.g i v) ≤ L * exp (-ν*(i:ℝ)))
  limits : ∀ U ∈ s, ∀ I ⊆ ball (0:ℝ) U.r, ∀ J ⊆ ball (0:ℝ) U.r,
    OrdConnected J → ∀ y ∈ J,
      (∃ l, Limit s U I J y r D B q l) ∧
      (J ⊆ ball y δ → ∀ x ∈ I, ∀ n : ℕ, ∃ (R : Slice U n r) (S : Itinerary A n),
        R.Tracks s S ∧ x ∈ R.I ∧ J ⊆ R.J)

/-- Existence of common data.
Choose the atlas and the rate before the initial labels and the passage. -/
theorem parameters (A : Flow M) : Nonempty (Parameters A) := by
  obtain ⟨η,he,he',hu,hs,s,hn,hc,hD⟩ := disk_atlas A
  obtain ⟨m,K,hm,hK,h⟩ := constants_flight he he'.le s hn
    (fun U hU p hp => (hD U hU p hp).regular)
  obtain ⟨r,δ,D,B,θ,hr,hδ,hD',hB,hθ,hθ',hl⟩ := relative_derivatives_for s hn hc hm hK he h
  obtain ⟨L,ν,hL,hν,hw⟩ := Slice.tracked_widths s hn
  obtain ⟨H,hH,ht⟩ := all_times s hn hD hu hs he he'.le
  obtain ⟨α,C,ha,ha',hC,h₁,h₂⟩ := two_exponents hn hc hD he he'.le he
  let q := max θ (exp (-ν*α))
  have hq : 0 < q := hθ.trans_le (le_max_left _ _)
  have hq' : q < 1 := max_lt hθ'
    (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hν) ha))
  have hq'' : exp (-ν*η) ≤ q := (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ha'.le (neg_nonpos.mpr hν.le))).trans (le_max_right _ _)
  refine ⟨⟨s,r,δ,D,B,q,η,α,C,L*r,ν,H,m,K,hn,hc,hr,hδ,hD',hB,hq,hq',he,ha,ha',he',
    hC,mul_nonneg hL hr.le,hν,hq'',le_max_right _ _,hH,hm,hK,h₁,h₂,h,ht,hw r hr,?_⟩⟩
  intro U hU I hI J hJ ho y hy
  obtain ⟨⟨l,hg⟩,hex⟩ := hl U hU I hI J hJ ho y hy
  exact ⟨⟨l,hg.slower hB hθ.le (le_max_left _ _)⟩,hex⟩

end Flows.Anosov.Relative
