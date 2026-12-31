import Flows.Billiards3D.Rotation.SweepGap

/-! # A lifted density on the open hemisphere -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
variable (F : Plane)



local notation "X" => E3 × E3
variable {x y : X} {A B : ℝ} {w : E2 → E2 → ℝ → ℝ}


/-- Regularity and support of a tube weight. -/
structure TubeWeight (w : E2 → E2 → ℝ → ℝ) (A B : ℝ) : Prop where
  radius : 0 ≤ A
  pos : 0 < B
  bound : ∀ u v s, w u v s ∈ Icc 0 B
  support : ∀ u v s, w u v s ≠ 0 → v ∈ region ∧ |s| ≤ A
  gap : ∀ u v s u' v' s', w u v s-w u' v' s' ≤ B*(‖u-u'‖+‖v-v'‖+|s-s'|)

/-- Lift of a tube weight to states. -/
def raw (w : E2 → E2 → ℝ → ℝ) (x : X) : ℝ :=
  if ‖x.2‖ = 1 ∧ 0 < ⟪x.2,F.N⟫ then w (foot F x.1 x.2) (dir F x.2) (signed F x.1 x.2)
  else 0

/-- A uniform bound on the lift. -/
theorem raw_bound (hw : TubeWeight w A B) (x : X) : raw F w x ∈ Icc 0 B := by
  unfold raw
  split
  · exact hw.bound _ _ _
  · exact ⟨le_rfl,hw.pos.le⟩

/-- Nonzero states are separated from the equator. -/
theorem active (hw : TubeWeight w A B) (hx : raw F w x ≠ 0) :
    ‖x.2‖ = 1 ∧ 1/2 ≤ ⟪x.2,F.N⟫ ∧ |signed F x.1 x.2| ≤ A := by
  unfold raw at hx
  split at hx
  next h =>
    obtain ⟨hv,hs⟩ := hw.support _ _ _ hx
    have ht := (unit F hv).2
    rw [lift_project F h.1 h.2.le] at ht
    exact ⟨h.1,ht,hs⟩
  next => exact (hx rfl).elim

/-- Uniform variation on the unit sphere. -/
theorem raw_gap (hw : TubeWeight w A B) (hy : ‖y.2‖ = 1) :
    raw F w x-raw F w y ≤ (10*(1+A)*B)*dist x y := by
  have hA := hw.radius
  have hB := hw.pos
  have hp : ‖x.2-y.2‖ ≤ dist x y := by rw [← dist_eq_norm,Prod.dist_eq]; exact le_max_right _ _
  by_cases hx : raw F w x = 0
  · exact (sub_nonpos.mpr (hx.le.trans (raw_bound F hw y).1)).trans (by positivity)
  obtain ⟨hu,ha,hs⟩ := active F hw hx
  by_cases hb : 1/4 ≤ ⟪y.2,F.N⟫
  · rw [raw,ite_eq_left ⟨hu,by linarith⟩,raw,ite_eq_left ⟨hy,by linarith⟩]
    refine (hw.gap _ _ _ _ _ _).trans ?_
    rw [mul_comm _ B,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hB.le
    linarith only [foot_gap F ha hb hs hy,signed_gap F ha hb hs,
      (project_le F x.2 y.2).trans hp,mul_nonneg hA (dist_nonneg (x := x) (y := y))]
  · have hd : 1 ≤ 4 * dist x y := by
      linarith only [ha,hb,(le_abs_self _).trans ((axial_gap F x.2 y.2).trans hp)]
    have he : 1 ≤ 10*(1+A)*dist x y := by nlinarith [dist_nonneg (x := x) (y := y)]
    linarith only [(raw_bound F hw x).2,(raw_bound F hw y).1,mul_le_mul_of_nonneg_left he hB.le]

/-- Measurability on the whole lift. -/
theorem raw_meas (hw : TubeWeight w A B) : Measurable (raw F w) := by
  have hb := hw.pos
  have hl : LipschitzWith ⟨3*B,by positivity⟩ (fun x : E2 × E2 × ℝ => w x.1 x.2.1 x.2.2) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist (w _ _ _) (w _ _ _) ≤ (3*B)*dist a b
    rw [Real.dist_eq]
    have h : ∀ p q : E2 × E2 × ℝ, w p.1 p.2.1 p.2.2 - w q.1 q.2.1 q.2.2 ≤ 3*B*dist p q := by
      intro p q
      refine (hw.gap _ _ _ _ _ _).trans ?_
      rw [← dist_eq_norm,← dist_eq_norm,← Real.dist_eq,mul_comm 3,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hb.le
      rw [Prod.dist_eq,Prod.dist_eq]
      generalize dist p.1 q.1 = r
      generalize dist p.2.1 q.2.1 = t
      generalize dist p.2.2 q.2.2 = s
      linarith [le_max_left r (max t s),(le_max_left t s).trans (le_max_right r _),
        (le_max_right t s).trans (le_max_right r _)]
    exact abs_sub_le_iff.mpr ⟨h a b,by rw [dist_comm]; exact h b a⟩
  unfold raw
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_eq_fun (show Measurable (fun x : X => ‖x.2‖) by fun_prop) (measurable_const (a := (1:ℝ)))).inter
      (measurableSet_lt (measurable_const (a := (0:ℝ))) (show Measurable (fun x : X => ⟪x.2,F.N⟫) by fun_prop))
  exact hl.continuous.measurable.comp (show Measurable (fun x : X =>
    (foot F x.1 x.2,dir F x.2,signed F x.1 x.2)) from by unfold foot signed; fun_prop)

end Flows.Billiards3D.Front.Rotation
