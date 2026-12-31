import Flows.Billiards3D.Transport.PartsInitial

/-! # Decay of the angular derivative along regular chart histories -/

open Billiard3D MeasureTheory Set Filter Topology
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Chart
open Angular
variable {T : Table} {P : Params} {D : Set E2} {L ν C : ℝ}


/-- Uniform angular decay along an itinerary.
The constants precede the chart, the number of reflections,
the plane, the tilt and the inverse coordinate map. -/
theorem branch_decay (T : Table) (P : Params) (hL : 0 ≤ L) (hν : ν ∈ Ico (0:ℝ) 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (D : Set E2) (k : ℕ) (N : ℕ → E2 → End3),
      IsOpen D → (∀ i < k, Impact T P D L (ν^(k-1-i)) (N i)) →
      ∀ᵐ u, u ∈ D → ∀ (F : Plane) (g X : E2 → E2) (a : E2) (l : ℝ),
        DifferentiableAt ℝ g (X u) → ‖fderiv ℝ g (X u)‖ ≤ L →
        DifferentiableAt ℝ X u → ‖fderiv ℝ X u‖ ≤ L →
        slope g (l • a) (X u) ∈ region →
        let Z := vertical F g a l ∘ X
        DifferentiableAt ℝ (vector N Z k) u ∧
          ‖vector N Z k u‖ + ‖fderiv ℝ (vector N Z k) u‖ ≤ B*(‖a‖*factor P^k) := by
  obtain ⟨C,hC,h⟩ := impact_derivatives T P hL
  obtain ⟨A,hA,hi⟩ := initial_angular hL
  let W := max C A
  have hw := hC.trans (le_max_left C A)
  have ht := sub_pos.mpr hν.2
  have hr := (factor_mem P).1
  refine ⟨W+(A+W*(1-ν)⁻¹*W/factor P),by unfold W; positivity,fun D k N hd hn => ?_⟩
  filter_upwards [h D k N ν hd hν.1 hn] with u hu
  intro hx F g X a l hg hb hX he hs Z
  obtain ⟨hz,hz',hz''⟩ := hi F g X a u l hg hb hX he hs
  obtain ⟨hv,hv',hv''⟩ := angular_bounds (P := P) (N := N) (k := k) hν hw hz
    (fun i h => (hu hx i h).1) (fun i h => (hn i h).norm hx)
    (fun i h => (hu hx i h).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left C A) (pow_nonneg hν.1 _)))
    (hz'.trans (mul_le_mul_of_nonneg_right (le_max_right C A) (norm_nonneg _))) hz''
  rw [add_mul]
  exact ⟨hv,add_le_add hv' hv''⟩

end Flows.Billiards3D.Front.Rotation.Chart
