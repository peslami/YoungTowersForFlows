module

public import Flows.Anosov.RelativeMotion.RelativeTerminalChart

/-! # Lifts of the two coordinate directions -/

@[expose] public section
open Set Real Metric Manifold Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Flow.Adapted
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {s : Finset (Box A)} {U V : Box A} {z : Coordinates} {T : ℝ} {e : ℝ × ℝ}

/-- Coordinate direction.
Select either of the two unit coordinate vectors. -/
def Direction (e : ℝ × ℝ) := e = (1,0) ∨ e = (0,1)

/-- Unit length.
Evaluate the norm in the coordinate product. -/
theorem Direction.unit (h : Direction e) : ‖e‖ = 1 := by
  rcases h with rfl|rfl <;> simp [Prod.norm_def]

/-- Strong direction.
Lift to a strong tangent vector by adding a vertical component. -/
theorem strong_direction (hz : z ∈ U.b.target) (he : Direction e) :
    let p := U.b.symm z
    let v := mfderiv Iᶜ I₃ U.b.symm z (e,-A.pull U.b z.1 e)
    v ∈ A.stable p ∨ v ∈ A.unstable p := by
  intro p v
  have hv : A.θ p v = 0 :=
    (U.adapted.pull (u := z.1) (t := z.2) hz e _).trans (add_neg_cancel _)
  have hq : chartVector U.b p v = (e,-A.pull U.b z.1 e) := U.adapted.right hz _
  have hp := U.b.map_target hz
  rcases he with he|he
  · exact Or.inr ((U.adapted.unstable hp).mpr ⟨hv,by rw [hq,he]⟩)
  exact Or.inl ((U.adapted.stable hp).mpr ⟨hv,by rw [hq,he]⟩)

/-- Projection of the differential.
Discard the initial time component after projecting. -/
theorem project_flight (hz : z ∈ domain A U.b V.b T) (e : ℝ × ℝ) (a : ℝ) :
    let p := U.b.symm z
    let v := mfderiv Iᶜ I₃ U.b.symm z (e,a)
    (fderiv ℝ (flight A U.b V.b T) z (e,0)).1 =
      (chartVector V.b (A.act T p) (A.push T p v)).1 := by
  intro p v
  have hq : A.act T p ∈ V.b.source := hz.2
  have hs := (A.spatial T).mdifferentiable (by decide) p
  have ht := (V.adapted.forward hq).comp p hs
  have hh := mfderiv_comp_apply_of_eq z ht (U.adapted.back hz.1) (rfl : U.b.symm z = p) (e,a)
  rw [mfderiv_comp_apply p (V.adapted.forward hq) hs,mfderiv_eq_fderiv] at hh
  let D := fderiv ℝ (flight A U.b V.b T) z
  have h : D (e,a) = chartVector V.b (A.act T p) (A.push T p v) := hh
  have hd := Passage.diagonal U.adapted V.adapted hz (0,a)
  have h₀ : (D (0,a)).1 = 0 := Prod.ext (hd.1 rfl) (hd.2 rfl)
  rw [← h,show (e,a) = (e,(0:ℝ)) + (0,a) by simp,map_add,Prod.fst_add,h₀,add_zero]

/-- Contracting flight.
Use a terminal box with a strictly contracted transverse component. -/
theorem contracted_flight (hc : ∀ p : M, ∃ V ∈ s, p ∈ V.core)
    (hz : z ∈ U.b.target) (he : Direction e) :
    ∃ T : ℝ, ∃ V ∈ s, A.act T (U.b.symm z) ∈ V.core ∧
      ‖(fderiv ℝ (flight A U.b V.b T) z (e,0)).1‖ < 1/8 := by
  obtain ⟨T,V,hV,hp,h⟩ := small_vector hc (strong_direction hz he)
  refine ⟨T,V,hV,hp,?_⟩
  have hd : z ∈ domain A U.b V.b T := ⟨hz,hp.1⟩
  rw [project_flight hd e (-A.pull U.b z.1 e)]
  exact (norm_fst_le _).trans_lt h

end Flows.Anosov.Relative
