import Flows.Billiards3D.Visits.VisitStable
import Mathlib.Topology.MetricSpace.Thickening

/-! # VisitCollar -/

open Billiard3D Set Metric
noncomputable section
namespace Flows.Billiards3D.Section.Orbit
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {z u v : Orbit T} {β C lam : ℝ} {n₀ N k : ℕ}

/-- Agreement through five times the final scale transfers
all the tests at smaller scales. -/
theorem InQ.fill (h : u.InQ z β n₀ N) (ha : Agree u v
    (Icc (-((N+5*k:ℕ):ℤ)) ((N+5*k:ℕ):ℤ))) (hg : v.Good β (k+1)) :
    v.InQ z β n₀ N := by
  refine ⟨(ha.symm.mono ?_).trans h.1,?_⟩
  · intro i hi
    simp only [mem_Icc] at hi ⊢
    omega
  intro l hl i hi
  by_cases he : k < l
  · exact hg l he i hi
  intro w hw
  refine h.2 l hl i hi w ((ha.shift i ?_).trans hw)
  intro j hj
  have hi' := abs_le.mp hi
  simp only [mem_Icc] at hj ⊢
  omega

/-- An open neighborhood of the compact cylinder suffices
for all the finite tests through scale k. -/
theorem collar (hT : T.FiniteHorizon) (hp : PairRates T C lam) (hb : 0 ≤ β)
    (S : Projection T M) (z : Orbit T) (n₀ N k : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : Orbit T, v.point S 0 ∈ thickening r (cylinder S z β n₀ N) →
      v.Good β (k+1) → v.InQ z β n₀ N := by
  let E := {x | ∀ v : Orbit T, v.point S 0 = x → v.Good β (k+1) → v.InQ z β n₀ N}
  have hs : cylinder S z β n₀ N ⊆ interior E := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨r,hr,ha⟩ := local_word hT S u (N+5*k)
    apply mem_interior_iff_mem_nhds.mpr
    refine Filter.mem_of_superset (Metric.ball_mem_nhds _ hr) ?_
    rintro _ hx v rfl
    exact hu.fill (ha v (by rw [dist_comm]; exact hx))
  obtain ⟨r,hr,ht⟩ := (compact_cylinder hT S hp z hb n₀ N).exists_thickening_subset_open
    isOpen_interior hs
  exact ⟨r,hr,fun v hv => interior_subset (ht hv) v rfl⟩

end Flows.Billiards3D.Section.Orbit
