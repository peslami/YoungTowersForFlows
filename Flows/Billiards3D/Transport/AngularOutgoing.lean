import Flows.Billiards3D.Transport.AngularIncoming

/-! # Uniform bounds on branches of the outgoing front -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular


variable {P : Params} {o : E3} {x y : E3 × E3} {r : ℝ} {K J : End3}

/-- Transverse coefficient on a single lifted branch.
The incoming state and curvature are compared in outgoing position coordinates. -/
theorem exit_lip (P : Params) (hr : 0 < r) (L : ℝ) (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : E3) (x y : E3 × E3) (j : Hit o r x) (l : Hit o r y)
      (K J : End3) (d : ℝ), 0 ≤ d → ‖x.2‖ = 1 → ‖y.2‖ = 1 →
      ⟪x.2,j.normal⟫ < 0 → ⟪y.2,l.normal⟫ < 0 →
      ray P j K ∈ Reflection.domain P → ray P l J ∈ Reflection.domain P →
      ‖exit P j-exit P l‖ ≤ L*d → ‖x-y‖ ≤ L*d → ‖K-J‖ ≤ L*d →
      ‖normal r⁻¹ j.normal x.2 j.τ P.sf K - normal r⁻¹ l.normal y.2 l.τ P.sf J‖ ≤ C*d := by
  obtain ⟨C,hC,h⟩ := projected_lip P (inv_pos.mpr hr)
  have := P.sf_pos
  refine ⟨C*(((1+r⁻¹)*(1+P.sf)+2)*L),by positivity,?_⟩
  intro o x y j l K J d _ hp hq hi hi' h₁ h₂ he hxy hk
  rw [← projected_eq j hr hi h₁,← projected_eq l hr hi' h₂,mul_assoc C]
  refine (h _ h₁ _ h₂).trans (mul_le_mul_of_nonneg_left ((ray_bound P j l hr hp hq K J).trans
    ?_) hC)
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (1+r⁻¹)*(1+P.sf))) hxy) hk).trans ?_
  exact le_of_eq (by ring)

/-- Uniform bound over the table.
Both comparisons use the same outgoing position distance. -/
theorem table_lip (T : Table) (P : Params) (L : ℝ) (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin T.k) (o : E3) (x y : E3 × E3)
      (j : Hit o (T.radius i) x) (l : Hit o (T.radius i) y)
      (K J : End3) (d : ℝ), 0 ≤ d → ‖x.2‖ = 1 → ‖y.2‖ = 1 →
      ⟪x.2,j.normal⟫ < 0 → ⟪y.2,l.normal⟫ < 0 →
      ray P j K ∈ Reflection.domain P → ray P l J ∈ Reflection.domain P →
      ‖exit P j-exit P l‖ ≤ L*d → ‖x-y‖ ≤ L*d → ‖K-J‖ ≤ L*d →
      ‖normal (T.radius i)⁻¹ j.normal x.2 j.τ P.sf K -
       normal (T.radius i)⁻¹ l.normal y.2 l.τ P.sf J‖ ≤ C*d := by
  choose C hC h using fun i => exit_lip P (T.radius_pos i) L hl
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro i o x y j l K J d hd hp hq hi hi' h₁ h₂ he hxy hk
  exact (h i o x y j l K J d hd hp hq hi hi' h₁ h₂ he hxy hk).trans
    (mul_le_mul_of_nonneg_right ((hB (Set.mem_range_self i)).trans (le_max_right _ _)) hd)

end Flows.Billiards3D.Front.Angular
