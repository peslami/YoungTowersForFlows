module

public import Flows.Anosov.Geometry.HeightsNeighborhood

/-! # Hölder control of small parallel sides -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Flow.Heights
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b : Chart M} {z : ℝ × ℝ} {r K c : ℝ}

/-- Contraction of lifted endpoints.
Apply the strong contraction estimates in the appropriate direction of time. -/
theorem Neighborhood.contraction (N : Neighborhood A b z r) (hb : A.Adapted b)
    (h : ∀ t : ℝ, 0 ≤ t → Plante.Contracts A A.stable t (K*exp (-c*t)) ∧
      Plante.Contracts A A.unstable (-t) (K*exp (-c*t)))
    {u v : ℝ × ℝ} (hu : u ∈ ball z N.ρ) (hv : v ∈ ball z N.ρ)
    {s : ℝ} (hs : (s = 1 ∧ v.1 = u.1) ∨ (s = -1 ∧ v.2 = u.2)) (n : ℕ) :
    dist (A.act (n*s) (disk b u))
      (A.act (n*s) (A.act (A.advance b u v 0) (disk b v))) ≤ K*exp (-c*n) := by
  obtain ⟨hl,ht⟩ := N.lifts _ hu _ hv
  unfold disk
  rw [← hb.2.2.2.1 _ _ (N.control _ hv _ hv _ ht).1]
  rcases hs with ⟨rfl,he⟩|⟨rfl,he⟩
  · rw [mul_one]
    exact hl.stable hb (h n (by positivity)).1 he
  rw [mul_neg_one]
  exact hl.unstable hb (h n (by positivity)).2 he

/-- Parallel sides.
Require both segments to lie along the same coordinate direction. -/
def Parallel (u v u' v' : ℝ × ℝ) :=
  (v.1 = u.1 ∧ v'.1 = u'.1) ∨ (v.2 = u.2 ∧ v'.2 = u'.2)

/-- Local comparison of side times.
Use the two contraction bounds and the comparison of elapsed times. -/
theorem local_sides (A : Flow M) :
    ∃ α : ℝ, 0 < α ∧ ∀ b : Chart M, A.Adapted b →
      ∀ z : ℝ × ℝ, (z,(0:ℝ)) ∈ b.target →
      ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
        ∀ u ∈ ball z ρ, ∀ v ∈ ball z ρ, ∀ u' ∈ ball z ρ, ∀ v' ∈ ball z ρ,
          Parallel u v u' v' →
          |A.advance b u v 0 - A.advance b u' v' 0| ≤ C * dist (u,v) (u',v') ^ α := by
  obtain ⟨K,c,hK,hc,h⟩ := Plante.rates A
  obtain ⟨r,L,hr,hL,g⟩ := compare_times A
  refine ⟨c/(c+L),by positivity,?_⟩
  intro b hb z hz
  obtain ⟨N⟩ := neighborhood hb hz hr
  have hC := N.bound
  refine ⟨N.ρ,(2*N.C+2*K*exp c)/r,N.radius,by positivity,?_⟩
  intro u hu v hv u' hu' v' hv' hp
  obtain ⟨s,hs,hs₁,hs₂⟩ : ∃ s : ℝ, |s| = 1 ∧
      ((s = 1 ∧ v.1 = u.1) ∨ (s = -1 ∧ v.2 = u.2)) ∧
      ((s = 1 ∧ v'.1 = u'.1) ∨ (s = -1 ∧ v'.2 = u'.2)) := by
    rcases hp with ⟨e,f⟩|⟨e,f⟩
    · exact ⟨1,abs_one,Or.inl ⟨rfl,e⟩,Or.inl ⟨rfl,f⟩⟩
    exact ⟨-1,by norm_num,Or.inr ⟨rfl,e⟩,Or.inr ⟨rfl,f⟩⟩
  have ht := (N.lifts _ hu _ hv).2
  have ht' := (N.lifts _ hu' _ hv').2
  have hd {a d : ℝ × ℝ} (ha : a ∈ ball z N.ρ) (hb : d ∈ ball z N.ρ) : dist a d ≤ 1 :=
    (dist_triangle_right _ _ z).trans ((add_le_add ha.le hb.le).trans
      ((two_mul _).symm.trans_le N.size))
  refine g hs ?_ hc hC.le hK.le dist_nonneg ?_ ?_ ?_
    (N.contraction hb h hu hv hs₁) (N.contraction hb h hu' hv' hs₂)
  · exact (abs_sub _ _).trans_lt ((add_lt_add ht ht').trans_le
      ((two_mul _).symm.trans_le N.short))
  · rw [Prod.dist_eq]
    exact max_le (hd hu hu') (hd hv hv')
  · have he := (N.control _ hu _ hu' 0 (by simpa using N.height)).2
    rw [A.zero,A.zero] at he
    rw [Prod.dist_eq]
    exact he.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hC.le)
  rw [Prod.dist_eq]
  exact (N.control _ hv _ hv' _ ht).2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hC.le)

end Flows.Anosov.Flow.Heights
