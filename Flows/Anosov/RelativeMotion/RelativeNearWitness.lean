module

public import Flows.Anosov.RelativeMotion.RelativeWitnessLimit

/-! # Lower bounds near a witness -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {P : Parameters A}

/-- Local lower bound.
Require the finite test to dominate the width on each qualifying passage. -/
def TestArc.lower (R : TestArc P) (h : Reference A V) (δ x z t p q c : ℝ) :=
  ∀ l > 0, ∀ B ≥ 0, ∀ H : ℝ, ∃ d > 0, ∀ a b : ℝ, a < b →
    Icc a b ⊆ ball x d → ∀ n (S : Itinerary A n) (F : Slice R.U n P.r),
      F.Tracks P.s S → OrdConnected F.I → Icc a b ⊆ F.I → Icc R.a R.b ⊆ F.J →
      l ≤ |coord S.f n b - coord S.f n a| →
      ∀ u ∈ Icc a b, ∀ τ : ℝ, |τ| ≤ H →
      (∀ i : ℕ, i ≤ n → h.jac i (A.act τ (disk R.U.b (u,R.y))) ≤ B * exp (2*δ*i)) →
      c * (b-a) ≤ |test (rho S.g n R.y) ((A.coefficients R.U.b).time a b) z t p q|

/-- For Lemma 13.5. Specified intervals.
Shrink the neighborhood while retaining the two test intervals. -/
theorem Parameters.specified_witness (P : Parameters A) :
    ∃ σ > 0, ∀ (h : Reference A V),
      (∀ p, DifferentiableAt ℝ (fun t => log (h.jac t p)) 0) →
      Continuous (divergence h) → ∀ δ : ℝ, 0 ≤ δ → P.q * exp (2*δ) < 1 →
      ∀ R : TestArc P, Icc R.a R.b ⊆ ball R.y σ → ∀ x ∈ R.I,
      improper A (Visits.signed (divergence h) δ true) (R.point x) ≠ ∞ →
      ∀ D, PowerLimit (Icc R.a R.b) P.α
        (fun v i k => project (R.W x) R.a R.b ((A.coefficients R.U.b).time x (x+v)) i k / v) D →
      ∀ z ∈ R.J, ∀ t ∈ R.J, z < t → ∀ p ∈ R.J, ∀ q ∈ R.J, p < q →
        test (R.W x) D z t p q ≠ 0 →
        R.lower h δ x z t p q (|test (R.W x) D z t p q| / 2) := by
  obtain ⟨σ,hσ,h⟩ := P.uniform_reslice
  refine ⟨σ,hσ,?_⟩
  intro g hd hc δ hδ he R hr x hx hf D hD z hz t ht hzt p hp q hq hpq hT l hl B hB H
  obtain ⟨l₀,l',_,_,hs⟩ := h l hl
  have hy := Ioo_subset_Icc_self (R.inside R.label)
  obtain ⟨T,hT'⟩ := hs R.U R.chart _ (R.inner hx) _ (R.full hy)
  obtain ⟨h₁,h₂⟩ := hT' _ R.full hy hr
  obtain ⟨d,h₃,h₄⟩ := TestArc.finite_test (R := R) (x := x) hd hc hx hf h₁ h₂ he hl hδ hB H
    hz ht hzt hp hq hpq hD hT
  obtain ⟨e,he',he''⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds (R.inner hx))
  refine ⟨min d e,lt_min h₃ he',?_⟩
  intro a b hab hi n S F hS ho hI hJ hL u hu τ hτ hj
  have hinner := hi.trans ((ball_subset_ball (min_le_right _ _)).trans he'')
  exact h₄ ⟨n,F,S,hS,ho,a,b,⟨hl,hab,hI,hL⟩,hinner,hJ,u,hu,hinner hu,τ,hτ,hj⟩
    (hi.trans (ball_subset_ball (min_le_left _ _)))

/-- For Lemma 13.5. Near a forward witness.
Choose a nonvanishing test before varying the passage. -/
theorem Parameters.near_witness (P : Parameters A) :
    ∃ σ > 0, ∀ (h : Reference A V),
      (∀ p, DifferentiableAt ℝ (fun t => log (h.jac t p)) 0) →
      Continuous (divergence h) → ∀ δ : ℝ, 0 ≤ δ → P.q * exp (2*δ) < 1 →
      ∀ R : TestArc P, Icc R.a R.b ⊆ ball R.y σ →
      ∀ x, R.ForwardWitness h δ x →
      ∃ z ∈ R.J, ∃ t ∈ R.J, z < t ∧ ∃ p ∈ R.J, ∃ q ∈ R.J, p < q ∧
        ∃ c > 0, R.lower h δ x z t p q c := by
  obtain ⟨σ,hσ,hs⟩ := P.specified_witness (V := V)
  refine ⟨σ,hσ,?_⟩
  rintro h hd hc δ hδ he R hr x ⟨hx,hf,D,hD,z,hz,t,ht,hzt,p,hp,q,hq,hpq,hT⟩
  exact ⟨z,hz,t,ht,hzt,p,hp,q,hq,hpq,_,half_pos (abs_pos.mpr hT),
    hs h hd hc δ hδ he R hr x hx hf D hD z hz t ht hzt p hp q hq hpq hT⟩

end Flows.Anosov.Relative
