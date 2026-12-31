module

public import Flows.Anosov.Passages.PassageOverlap

/-! # Inverting the projected derivative -/

@[expose] public section
open Set Filter Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b c : Chart M} {T : ℝ} {z : Coordinates}

/-- Inverse flight.
Use the opposite time map on the domain of the passage. -/
theorem reverse_flight (hz : z ∈ domain A b c T) :
    flight A b c T z ∈ domain A c b (-T) ∧
      flight A c b (-T) (flight A b c T z) = z := by
  have hq : A.act T (b.symm z) ∈ c.source := hz.2
  have he : A.act (-T) (c.symm (flight A b c T z)) = b.symm z := by
    simp only [flight,Function.comp_apply,c.left_inv hq,A.add,neg_add_cancel,A.zero]
  refine ⟨⟨c.map_source hq,?_⟩,?_⟩
  · change A.act (-T) (c.symm (flight A b c T z)) ∈ b.source
    rw [he]
    exact b.map_target hz.1
  change b (A.act (-T) (c.symm (flight A b c T z))) = z
  rw [he,b.right_inv hz.1]

/-- Nonvanishing from invertibility.
Differentiate the inverse identity and use diagonality of the two horizontal derivatives. -/
theorem flight_nonzero (hb : A.Adapted b) (hc : A.Adapted c)
    (hz : z ∈ domain A b c T) (a : Bool) :
    0 < |coefficient a (fderiv ℝ (flight A b c T) z)| := by
  have hq := (reverse_flight hz).1
  have he : flight A c b (-T) ∘ flight A b c T =ᶠ[𝓝 z] id :=
    ((open_domain A b c T).eventually_mem hz).mono fun _ hw => (reverse_flight hw).2
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (flight_diff hc hb hq) (flight_diff hb hc hz),fderiv_id] at hd
  have h (v : Coordinates) : fderiv ℝ (flight A c b (-T)) (flight A b c T z)
      (fderiv ℝ (flight A b c T) z v) = v :=
    congrArg (fun L : Coordinates →L[ℝ] Coordinates => L v) hd
  apply abs_pos.mpr
  intro h₀
  cases a
  · have hh := (Passage.diagonal hc hb hq _).2
      (show (fderiv ℝ (flight A b c T) z second).1.2 = 0 from h₀)
    rw [h] at hh
    exact one_ne_zero (α := ℝ) hh
  have hh := (Passage.diagonal hc hb hq _).1
    (show (fderiv ℝ (flight A b c T) z first).1.1 = 0 from h₀)
  rw [h] at hh
  exact one_ne_zero (α := ℝ) hh

end Flows.Anosov.Passage
