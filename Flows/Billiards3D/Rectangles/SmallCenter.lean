import Flows.Billiards3D.Rectangles.SmallChart

/-! # SmallCenter -/

open Billiard3D Billiard3D.Table Real Set Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Window
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {x y : E3 × E3} {r K : ℝ}

variable (w : Orbit T)

/-- The reference axes are the outward normal
and the outgoing velocity at collision zero. -/
def frames : PairFrame :=
  ⟨Frame.make (w.normal 0) (w.normal_unit _),Frame.make (w.v 0) (w.v_unit _),
    T.ctr (w.ball 0).1 (w.ball 0).2,w.radius 0,w.radius_pos _⟩

/-- The reference collision satisfies all three
strict inequalities defining the region of the two caps. -/
theorem interior : w.col 0 ∈ (frames w).region := by
  change w.radius 0/2 < ⟪w.normal 0,w.radial 0⟫ ∧
    1/2 < ⟪w.v 0,w.v 0⟫ ∧ 0 < ⟪w.v 0,w.radial 0⟫
  refine ⟨?_,?_,(w.outgoing 0).2.choose_spec.choose_spec.2⟩
  · have h := w.radius_pos 0
    rw [Orbit.normal,real_inner_smul_left,real_inner_self_eq_norm_sq,w.radial_norm,
      sq,← mul_assoc,inv_mul_cancel₀ h.ne',one_mul]
    linarith
  rw [real_inner_self_eq_norm_sq,w.v_unit]
  norm_num

/-- Contact. -/
theorem contact : (frames w).cap ⊆ T.M :=
  fun _ hx => ⟨hx.2.2,_,_,hx.2.1,hx.1.2.2.le⟩

/-- The separation of lifted balls identifies the
obstacle for each contact in a neighborhood of the reference. -/
theorem same (hT : T.FiniteHorizon) (hx : x ∈ T.M)
    (hd : dist x.1 (w.q 0) < 4 * offset T) :
    ‖x.1 - (frames w).o‖ = (frames w).r := by
  obtain ⟨i,a,ha,_⟩ := hx.2
  by_cases he : w.ball 0 = (i,a)
  · change ‖x.1 - T.ctr (w.ball 0).1 (w.ball 0).2‖ = T.radius (w.ball 0).1
    rw [he]
    exact ha
  have hf := (offset_separation hT).far (w.sphere 0) he
  have hu := norm_sub_le (x.1 - T.ctr i a) (x.1 - w.q 0)
  rw [sub_sub_sub_cancel_left,ha] at hu
  rw [dist_eq_norm] at hd
  change T.radius i + 4 * offset T ≤ ‖w.q 0 - T.ctr i a‖ at hf
  linarith

/-- The section has a coordinate window at every
regular orbit, with the stated reference axes. -/
theorem exists_window (hT : T.FiniteHorizon) :
    ∃ W : Data T, W.center = w.atSection 0 ∧ W.F = frames w := by
  let f (y : E3 × E3) := flow0 (-(offset T)) y
  have hf : Continuous f := by
    unfold f flow0
    fun_prop
  have he : f (w.atSection 0) = w.col 0 := by
    rw [w.shifted hT]
    exact cancel _ _
  have ho := ((frames w).open_region.preimage hf).inter
    (isOpen_ball (x := w.q 0) (ε := 4*offset T) |>.preimage hf.fst)
  have hm : w.atSection 0 ∈ f ⁻¹' (frames w).region ∩
      (fun y => (f y).1) ⁻¹' ball (w.q 0) (4*offset T) := by
    simp only [mem_inter_iff,mem_preimage,he]
    exact ⟨interior w,mem_ball_self (mul_pos (by norm_num) (offset_pos hT))⟩
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho _ hm
  refine ⟨⟨frames w,w.atSection 0,min r (1/4),lt_min hr (by norm_num),
    min_le_right _ _,hT,w.on_section 0,?_,contact w⟩,rfl,rfl⟩
  rintro y ⟨hy,a,ha,rfl⟩
  have hu := hs (ball_subset_ball (min_le_left _ _) hy)
  have hh : f (T.flow (offset T) a) ∈ T.M := by
    rw [(offset_separation hT).flow_eq (offset_lt hT) ha]
    unfold f
    rw [cancel]
    exact ha
  exact ⟨hu.1,same w hT hh (mem_ball.mp hu.2),hh.1⟩

end Flows.Billiards3D.Section.Window
