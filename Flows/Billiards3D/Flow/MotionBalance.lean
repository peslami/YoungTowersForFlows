import Flows.Billiards3D.Flow.MotionArc

/-! # MotionBalance -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Motion

variable {T : Table} {x y : E3 × E3} {s t : ℝ}


open Volume
local notation "X" => E3 × E3

open scoped ENNReal
variable (hT : T.FiniteHorizon)

variable {f : Phase T → ℝ≥0∞}

/-- Split a half-open interval and translate its second part. -/
theorem split_arc {g : ℝ → ℝ≥0∞} (hg : Measurable g) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫⁻ r in Ico 0 s, g r) + (∫⁻ r in Ico 0 t, g (s+r)) = ∫⁻ r in Ico 0 (s+t), g r := by
  have e := setLIntegral_map (μ := (volume : Measure ℝ)) (s := Ico s (s+t))
    measurableSet_Ico hg (measurePreserving_add_left volume s).measurable
  have he : (fun r => s + r) ⁻¹' Ico s (s+t) = Ico 0 t := by
    ext r
    simp [mem_Ico]
  rw [(measurePreserving_add_left volume s).map_eq,he] at e
  rw [← e,← lintegral_union measurableSet_Ico Ico_disjoint_Ico_same,
    Ico_union_Ico_eq_Ico hs (le_add_of_nonneg_right ht)]

/-- Orbit meas. -/
theorem orbit_meas (hf : Measurable f) (x : X) :
    Measurable (fun r => f (project hT (T.flow r x))) :=
  hf.comp ((project_meas hT).comp ((flow_meas T).comp (measurable_id.prodMk measurable_const)))

/-- Arc add. -/
theorem arc_add (hf : Measurable f) (hx : x ∈ T.Omega) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    arc hT f x s + arc hT f (T.flow s x) t = arc hT f x (s+t) := by
  refine Eq.trans ?_ (split_arc (orbit_meas hT hf x) hs ht)
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ico
  intro r hr
  dsimp only
  rw [flow_add_of_finiteHorizon hT hx.2.1 hs hr.1]

/-- Arc evolve. -/
theorem arc_evolve (hf : Measurable f) (hx : x ∈ T.Omega) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    arc hT f x t + arc hT (f ∘ evolve hT t) x s = arc hT f x (t+s) := by
  refine Eq.trans ?_ (split_arc (orbit_meas hT hf x) ht hs)
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ico
  intro r hr
  dsimp only
  rw [Function.comp_apply,evolve_nonneg hT (physical_omega (flow_mem_Omega hx hr.1)) ht,
    add_comm t r,flow_add_of_finiteHorizon hT hx.2.1 hr.1 ht]

/-- Trading the order of the elapsed time and the first
flight changes the initial segment to one starting at the next collision. -/
theorem exchange (hf : Measurable f) (hx : x ∈ T.MPos) (ht : 0 ≤ t) :
    arc hT f x t + arc hT (f ∘ evolve hT t) x (T.tau1 x) =
      arc hT f (T.F x) t + arc hT f x (T.tau1 x) := by
  have ho := M_subset_Omega (MPos_subset_M hx)
  rw [arc_evolve hT hf ho (T.tau1_nonneg x) ht,add_comm t,add_comm (arc hT f (T.F x) t),
    ← at_first (hasCol_of_finiteHorizon hT ho),arc_add hT hf ho (T.tau1_nonneg x) ht]

end Flows.Billiards3D.Motion
