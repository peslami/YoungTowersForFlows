module

public import Flows.Anosov.RelativeMotion.RelativeIntervalEstimates

/-! # Projected and unprojected estimates at finite depth -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M}

/-- For Lemma 13.3. Uniform circuit bounds.
Fix one reference Jacobian and allow any two terminal unstable labels. -/
theorem Parameters.finite_bounds (P : Parameters A) (h : Reference A V)
    (T : ℝ) {l : ℝ} (hl : 0 < l) :
    ∃ K > 0, ∀ U ∈ P.s, ∀ v t : ℝ, v < t → Icc v t ⊆ ball (0:ℝ) U.r →
    ∀ y ∈ Icc v t, ∀ c d : ℝ, c < d → Icc c d ⊆ ball (0:ℝ) U.r →
    ∀ x ∈ Icc c d, ∀ τ : ℝ, |τ| ≤ T →
    ∀ n (R : Slice U n P.r) (S : Itinerary A n), R.Tracks P.s S →
    R.I = Icc c d → Icc v t ⊆ R.J → l ≤ |coord S.f n d - coord S.f n c| →
    ∀ a ∈ Icc c d, ∀ b ∈ Icc c d, ∀ z ∈ Icc v t, ∀ u ∈ Icc v t,
    let J := fun i : ℕ => h.jac i (A.act τ (disk U.b (x,y)))
    let L := K*(d-c)*|coord S.f n b - coord S.f n a|^P.α*|u-z|^P.α
    let f := (A.coefficients U.b).time a b
    |project (rho S.g n y) v t f z u| ≤ L*(1+∑ i ∈ Finset.range (n+1), P.q^i * J i) ∧
    |f z u| ≤ L*(1+∑ i ∈ Finset.range (n+1), J i) := by
  obtain ⟨G,_,hg⟩ := P.at_reference h T
  refine ⟨P.common G l,P.common_pos G hl,?_⟩
  intro U hU v t hv hJ y hy c d hd hI x hx τ hτ n R S hS hR hj hf a ha b hb z hz u hu
  obtain ⟨w,hw⟩ := (P.limits U hU _ hI _ hJ ordConnected_Icc y hy).1
  have hi : Icc c d ⊆ R.I := hR.ge
  have hh := hg U _ _ y w hw hy x hx τ hτ n R S hS (hi hx) hj
  have hr : Reached (P := P) R S c d l := ⟨hl,hd,hi,hf⟩
  obtain ⟨ha',hb',_⟩ := hh.circuits hr (by rw [hR]; exact ordConnected_Icc)
    (hi ha) (hi hb) hv (hw.weight ordConnected_Icc hx)
  constructor
  · refine (hb' z hz u hu).trans_eq ?_
    dsimp only
    rw [Real.dist_eq]
    ring
  refine (ha' z hz u hu).trans_eq ?_
  dsimp only
  rw [Real.dist_eq]
  ring

end Flows.Anosov.Relative
