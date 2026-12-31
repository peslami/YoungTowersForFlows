import Flows.Billiards3D.Exchange.Regular

/-! # Back -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table}

open Motion
variable (hT : T.FiniteHorizon)

/-- Read a collision on the shifted section and recover
the collision chosen by the Borel representative. -/
def readPoint (x : E3 × E3) := project hT (flow0 (Section.offset T) x)
/-- Collision at. -/
def collisionAt (p : Phase T) := flow0 (-(Section.offset T)) (lift p)
/-- Previous. -/
def previous (p : Phase T) :=
  readPoint hT (T.star (T.F (T.star (collisionAt p))))
/-- Next point. -/
def nextPoint (p : Phase T) := readPoint hT (T.F (collisionAt p))

/-- Read meas. -/
theorem read_meas : Measurable (readPoint hT) :=
  (project_meas hT).comp (continuous_flow0 _).measurable
/-- Collision meas. -/
theorem collision_meas : Measurable (collisionAt (T := T)) :=
  (continuous_flow0 _).measurable.comp (lift_meas T)
/-- Previous meas. -/
theorem previous_meas : Measurable (previous hT) :=
  (read_meas hT).comp (measurable_star.comp (measurable_F.comp (measurable_star.comp collision_meas)))
/-- Next point meas. -/
theorem nextPoint_meas : Measurable (nextPoint hT) :=
  (read_meas hT).comp (measurable_F.comp collision_meas)

/-- Read shift. -/
theorem read_shift (v : Fin 3 → ℤ) (x : E3 × E3) :
    readPoint hT (tshift v x) = readPoint hT x := by
  rw [readPoint,flow0_tshift,project_shift,readPoint]

/-- Read orbit. -/
theorem read_orbit (w : Orbit T) (i : ℤ) :
    readPoint hT (w.col i) = w.point (periodic hT) i := by
  change _ = project hT (w.atSection i)
  rw [w.shifted hT]; rfl

/-- Recover. -/
theorem recover (w : Orbit T) (i : ℤ) :
    ∃ v, collisionAt (w.point (periodic hT) i) = tshift v (w.col i) := by
  obtain ⟨v,hv⟩ := Volume.reduce_shift (w.atSection i)
  refine ⟨v,?_⟩
  change flow0 _ (rep (project hT (w.atSection i)).val) = _
  rw [project_val hT (w.in_model hT i),rep_proj,hv,flow0_tshift,w.shifted hT,flow0_flow0,
    add_neg_cancel,flow0_zero']

/-- Both choices of direction agree with the lifted orbit. -/
theorem return_orbit (w : Orbit T) (i : ℤ) :
    nextPoint hT (w.point (periodic hT) i) = w.point (periodic hT) (i+1) ∧
    previous hT (w.point (periodic hT) (i+1)) = w.point (periodic hT) i := by
  obtain ⟨v,hv⟩ := recover hT w i
  obtain ⟨u,hu⟩ := recover hT w (i+1)
  have he := (F_star_F (w.outgoing i) (w.hit i)).2.2
  rw [w.step] at he
  have hm := MPos_subset_M (w.outgoing i)
  constructor
  · rw [nextPoint,hv,F_tshift,read_shift,w.step,read_orbit]
  rw [previous,hu,star_tshift (MPos_subset_M (w.outgoing _)),F_tshift,he,
    star_tshift (MPos_subset_M (star_mem_MPos (w.outgoing i))),star_star hm,read_shift,read_orbit]

/-- Flat apply. -/
theorem flat_apply {E : Set (Phase T)} (he : MeasurableSet E) :
    flat (periodic hT) E = T.mu (readPoint hT ⁻¹' E) := by
  rw [flat,Measure.map_apply (periodic hT).borel he,
    muFlat_apply (Section.offset_separation hT) (Section.offset_lt hT)
      ((periodic hT).borel he)]
  rfl

/-- Flat shift. -/
theorem flat_shift {E : Set (Phase T)} (he : MeasurableSet E) :
    T.mu (T.F ⁻¹' (readPoint hT ⁻¹' E)) = flat (periodic hT) E := by
  rw [flat_apply hT he]
  refine mu_preimage_F hT ((read_meas hT) he) ?_
  intro v x
  simp only [mem_preimage,read_shift]

/-- Projected normalized flux is invariant in both directions. -/
theorem flat_previous {E : Set (Phase T)} (he : MeasurableSet E) :
    flat (periodic hT) (previous hT ⁻¹' E) = flat (periodic hT) E := by
  rw [← flat_shift hT ((previous_meas hT) he),flat_apply hT he]
  apply measure_congr
  filter_upwards [ae_orbit hT] with x hx
  obtain ⟨w,rfl⟩ := hx
  simp only [mem_preimage,w.step,read_orbit,(return_orbit hT w 0).2]

/-- Flat next point. -/
theorem flat_nextPoint {E : Set (Phase T)} (he : MeasurableSet E) :
    flat (periodic hT) (nextPoint hT ⁻¹' E) = flat (periodic hT) E := by
  rw [flat_apply hT ((nextPoint_meas hT) he),← flat_shift hT he]
  apply measure_congr
  filter_upwards [ae_orbit hT] with x hx
  obtain ⟨w,rfl⟩ := hx
  simp only [mem_preimage,w.step,read_orbit,(return_orbit hT w 0).1]

end Flows.Billiards3D.Section
