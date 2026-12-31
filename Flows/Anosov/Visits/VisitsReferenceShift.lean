module

public import Flows.Anosov.Visits.VisitsShiftSquare

/-! # Changing the origin of a strong unstable arc -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}


/-- Uniform time bound.
Keep both labels in the same disk. -/
theorem disk_bound (U : Passage.Box A) (t : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ x ∈ labels U, ∀ y ∈ labels U, |t+(outer_origin U).u x y| ≤ T := by
  let R := outer_origin U
  have hs : IsCompact (R.I ×ˢ R.J) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hc := (continuous_shifts R hs).1.snd.comp
    (continuous_id.prodMk (continuous_const (y := t))).continuousOn
    (show MapsTo (fun z : ℝ × ℝ => (z,t)) (R.I ×ˢ R.J) ((R.I ×ˢ R.J) ×ˢ univ)
      from fun _ h => ⟨h,mem_univ _⟩)
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨max 1 C,lt_max_of_lt_left zero_lt_one,?_⟩
  intro x hx y hy
  have h := hC (x,y) ⟨hx,hy⟩
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_right _ _)

/-- Change of origin.
Use the same time displacement along the entire strong unstable plaque. -/
theorem disk_translate {x u y : ℝ} (hx : x ∈ labels U) (hu : u ∈ labels U)
    (hy : y ∈ labels U) (t : ℝ) :
    let R := outer_origin U
    strong R ((u,y),t) = A.act (t+R.u x y) ((disk_origin U hx hy).oU u y) := by
  intro R
  let S := disk_origin U hx hy
  have h : R.u u y - R.u x y = S.u u y - S.u x y :=
    (R.regular.unstable R.ha hx hu hy).trans (S.regular.unstable S.ha hx hu hy).symm
  have h₀ : S.u x y = 0 := by
    simp [S,disk_origin,Heights.u,Circulation.Form.unstableOrigin]
  change A.act t (A.act (R.u u y) _) = A.act (t+R.u x y) (A.act (S.u u y) _)
  rw [A.add,A.add,show t + R.u u y = t + R.u x y + S.u u y by linarith only [h,h₀]]

end Flows.Anosov.Visits
