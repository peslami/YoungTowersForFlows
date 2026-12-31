import Flows.Billiards3D.Geometry.Reverse
import Flows.Billiards3D.Geometry.Incidence

/-! # Uniform slope constants -/

open Billiard3D Real Set
namespace Flows.Billiards3D.Section.Curvature

/-- For Lemma 19.5. A uniform slope estimate. Fix the rate before the lower cosine coefficient.
Finite horizon supplies the incidence estimate in both time directions. -/
theorem slope_table {T : Table} (hT : T.FiniteHorizon) :
    ∃ c : ℝ, 0 < c ∧ ∀ e : ℝ, 0 < e → ∃ B : ℝ, 0 < B ∧
    ∀ β ≤ c, ∀ m : ℕ, ∀ z w u : Orbit T, Slow z β e → Slow w β e → Slow u β e →
      Agree z w (Icc (-(m:ℤ)) m) → Agree z u (Icc (-(m:ℤ)) m) →
      (Agree w u (Iic 0) →
        ‖dv w u 0 - unstable z 0 (transverse (z.v 0) (dq w u 0))‖ ≤ B*exp (-c*m)*‖dq w u 0‖) ∧
      (Agree w u (Ici 0) →
        ‖dv w u 0 - stable z 0 (transverse (z.v 0) (dq w u 0))‖ ≤ B*exp (-c*m)*‖dq w u 0‖) := by
  obtain ⟨c,hc,h⟩ := slope hT (Orbit.incidence hT)
  refine ⟨c,hc,fun e he => ?_⟩
  obtain ⟨B,hB,h'⟩ := h e he
  exact ⟨B,hB,fun β hb m z w u hz hw _ => h' β hb m z w u hz hw⟩

end Flows.Billiards3D.Section.Curvature
