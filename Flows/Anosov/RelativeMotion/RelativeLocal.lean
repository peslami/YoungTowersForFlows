module

public import Flows.Anosov.RelativeMotion.RelativeRange

/-! # Local bounds for the stable coefficient -/

@[expose] public section
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {U V : Box A} {η m H : ℝ}

/-- Comparison on one branch.
Use only the second coordinate of nearby points. -/
theorem near_change (h : Estimate η m H U V false) {v : Coordinates}
    (hv : v ∈ U.overlap V) :
    ∃ r > 0, ∀ z ∈ U.overlap V, ∀ w ∈ U.overlap V,
      z ∈ ball v r → w ∈ ball v r →
      |change U V z-change U V w| ≤ H * dist z.1.2 w.1.2 ^ η := by
  obtain ⟨_,_,he⟩ := product U.adapted V.adapted (U.overlap_domain V hv)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (he.and ((open_domain _ _ _ _).mem_nhds (U.overlap_domain V hv)))
  have hs (z) (hz : z ∈ ball v r) : change U V z =
      deriv (secondMap A U.b V.b 1 v) z.1.2 := by
    have hd := flight_diff U.adapted V.adapted (hb hz).2
    exact (coefficients hd (f := firstMap A U.b V.b 1 v)
      ((isOpen_ball.eventually_mem hz).mono fun _ hw => (hb hw).1)).2
  refine ⟨r,hr,?_⟩
  intro z hz w hw hz' hw'
  let u : Coordinates := ((z.1.1,w.1.2),z.2)
  have hu : u ∈ ball v r := by
    simp only [u,mem_ball,Prod.dist_eq,max_lt_iff] at hz' hw' ⊢
    exact ⟨⟨hz'.1.1,hw'.1.2⟩,hz'.2⟩
  have ht : change U V u = change U V w := (hs u hu).trans (hs w hw').symm
  have hd : dist z u = dist z.1.2 w.1.2 := by simp [u,Prod.dist_eq]
  rw [← hd]
  exact (h z hz).2 w hw u ht

/-- Comparison across a connected interval.
Use a finite cover to pass from the local modulus to a uniform bound. -/
theorem change_bound (h : Estimate η m H U V false) (hH : 0 ≤ H) (he : 0 < η) :
    ∃ K ≥ 0, ∀ (J : Set ℝ) (Z : ℝ → Coordinates) (d : ℝ), 0 ≤ d →
    OrdConnected J → MapsTo Z J (U.overlap V) → ContinuousOn (change U V ∘ Z) J →
    (∀ x ∈ J, ∀ y ∈ J, dist (Z x).1.2 (Z y).1.2 ≤ d) →
    ∀ x ∈ J, ∀ y ∈ J, |change U V (Z x)-change U V (Z y)| ≤ K * d^η := by
  classical
  choose r hr hb using fun z : U.overlap V => near_change h z.2
  obtain ⟨s,ht⟩ := (U.compact_overlap V).elim_finite_subcover
    (fun z : U.overlap V => ball z.val (r z)) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr ⟨z,hz⟩)⟩)
  refine ⟨2*s.card*H,by positivity,?_⟩
  intro J Z d hd ho hm hc hh
  rw [mul_assoc (2*(s.card:ℝ)) H]
  refine range_bound s (fun z => Z ⁻¹' ball z.val (r z)) (by positivity) ho hc
    (fun _ hx => by obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp (ht (hm hx)); exact ⟨i,hi,hz⟩) ?_
  intro i _ x hx y hy ha hb'
  exact (hb i _ (hm hx) _ (hm hy) ha hb').trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hh _ hx _ hy) he.le) hH)

end Flows.Anosov.Relative
