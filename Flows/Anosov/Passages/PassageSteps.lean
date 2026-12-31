module

public import Flows.Anosov.Passages.PassageVariation

/-! # Regularity along a passage -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Passage.Itinerary
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {η m H : ℝ} {n i : ℕ} {I J : Set ℝ} {p : M} (S : Itinerary A n)

/-- Coordinates in the step domain.
Apply the iteration formula to a point following the itinerary. -/
theorem at_step (hi : i < n) (hp : S.follows p) :
    (S.W i).b (A.act i p) ∈ (S.W i).overlap (S.W (i+1)) := by
  refine ⟨A.act i p,⟨hp.1 i hi.le,?_⟩,rfl⟩
  change A.act 1 (A.act i p) ∈ (S.W (i+1)).outerBox
  rw [A.add,add_comm (1:ℝ)]
  simpa only [Nat.cast_succ] using hp.1 (i+1) hi

/-- Regularity of both sequences of scalar maps.
Use a representative for each pair of initial labels. -/
theorem steps (hm : 0 < m) (hH : 0 ≤ H) (he : 0 < η)
    (h : ∀ i < n, ∀ a, Estimate η m H (S.W i) (S.W (i+1)) a)
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (hp : ∀ x ∈ I, ∀ y ∈ J, ∃ p, S.follows p ∧ ((S.W 0).b p).1 = (x,y)) :
    Regular S.f I n m H η ∧ Regular S.g J n m H η := by
  have hv (i : ℕ) (hi : i < n) (x) (hx : x ∈ I) (y) (hy : y ∈ J)
      (u) (hu : u ∈ I) (v) (hv : v ∈ J) :
      DifferentiableAt ℝ (S.f i) (coord S.f i x) ∧ DifferentiableAt ℝ (S.g i) (coord S.g i y) ∧
      m ≤ |deriv (S.f i) (coord S.f i x)| ∧ m ≤ |deriv (S.g i) (coord S.g i y)| ∧
      |deriv (S.f i) (coord S.f i x) - deriv (S.f i) (coord S.f i u)| ≤
        H * dist (coord S.f i x) (coord S.f i u) ^ η ∧
      |deriv (S.g i) (coord S.g i y) - deriv (S.g i) (coord S.g i v)| ≤
        H * dist (coord S.g i y) (coord S.g i v) ^ η := by
    obtain ⟨p,hp',ha⟩ := hp x hx y hy
    obtain ⟨q,hq,hb⟩ := hp u hu v hv
    have hh := S.variation hi (h i hi) (hp'.2 i hi) (hq.2 i hi)
      (S.at_step hi hp') (S.at_step hi hq)
    rw [S.read hp' hi.le,S.read hq hi.le,ha,hb] at hh
    exact hh
  obtain ⟨x,hx⟩ := hI
  obtain ⟨y,hy⟩ := hJ
  exact ⟨⟨hm,hH,he,fun i hi u hu => (hv i hi u hu y hy x hx y hy).1,
    fun i hi u hu => (hv i hi u hu y hy x hx y hy).2.2.1,
    fun i hi u hu v hv' => (hv i hi u hu y hy v hv' y hy).2.2.2.2.1⟩,
    ⟨hm,hH,he,fun i hi v hv' => (hv i hi x hx v hv' x hx y hy).2.1,
    fun i hi v hv' => (hv i hi x hx v hv' x hx y hy).2.2.2.1,
    fun i hi v hv' w hw => (hv i hi x hx v hv' x hx w hw).2.2.2.2.2⟩⟩

end Flows.Anosov.Passage.Itinerary
