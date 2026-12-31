import Flows.Billiards3D.Transport.GuardLabels

/-! # Measurable representatives on the plane and tilt labels -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

open Rotation
variable {z a : E2} {r d L : ℝ} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
/-- DiskCoord. -/
def diskCoord (z : E2) (d : ℝ) (p : E2 × ℝ) : E2 × ℝ := by
  classical
  exact if p ∈ ball z d ×ˢ Icc (0:ℝ) 1 then p else (z,0)

/-- DiskCoord meas. -/
theorem diskCoord_meas (z : E2) (d : ℝ) : Measurable (diskCoord z d) := by
  classical
  exact Measurable.ite (measurableSet_ball.prod measurableSet_Icc) measurable_id measurable_const

/-- DiskCoord mem. -/
theorem diskCoord_mem (z : E2) (hd : 0 < d) (p : E2 × ℝ) :
    diskCoord z d p ∈ ball z d ×ˢ Icc (0:ℝ) 1 := by
  unfold diskCoord
  split
  · assumption
  exact ⟨mem_ball_self hd,le_rfl,zero_le_one⟩

/-- The actual section point on every admissible label. -/
def point (T : Table) (P : Params) (F : Plane) (τ : E2 → ℝ) (g : E2 → E2)
    (z a : E2) (r : ℝ) (n : ℕ) (p : E2 × ℝ) : Phase :=
  state T P F τ g z ((diskCoord z r p).2 • a) (diskCoord z r p).1 n

/-- Agreement on the disk including both endpoint tilts. -/
theorem point_eq {u : E2} {l : ℝ} (hu : u ∈ ball z r) (hl : l ∈ Icc (0:ℝ) 1) (n : ℕ) :
    point T P F τ g z a r n (u,l) = state T P F τ g z (l • a) u n := by
  rw [point,diskCoord,ite_eq_left (show (u,l) ∈ ball z r ×ˢ Icc (0:ℝ) 1 from ⟨hu,hl⟩)]

/-- Measurable extension by the disk center. -/
theorem diskCoord_comp {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    {f : E2 → M} (z : E2) (d : ℝ) (hf : ∀ u ∈ ball z d, ContinuousAt f u) :
    Measurable fun p => f (diskCoord z d p).1 := by
  classical
  let D := ball z d ×ˢ Icc (0:ℝ) 1
  have hm : ContinuousOn (fun p : E2 × ℝ => f p.1) D :=
    fun p hp => ((hf p.1 hp.1).comp continuousAt_fst).continuousWithinAt
  rw [show (fun p => f (diskCoord z d p).1) =
      D.piecewise (fun p => f p.1) (fun _ => f z) by
    ext p; unfold diskCoord Set.piecewise D; split <;> rfl]
  exact hm.measurable_piecewise continuousOn_const (measurableSet_ball.prod measurableSet_Icc)

/-- Joint measurability for each collision index. -/
theorem point_meas (hd : r ≤ d) (hs : Regular (ball z d) τ g L) (n : ℕ) :
    Measurable (point T P F τ g z a r n) := by
  let Y := diskCoord z r
  have hy : Measurable Y := diskCoord_meas z r
  have hg : Measurable (fun p => g (Y p).1) :=
    diskCoord_comp _ _ fun _ hx => (hs.smooth _ (ball_subset_ball hd hx)).1.continuousAt
  have ht : Measurable (fun p => τ (Y p).1) :=
    diskCoord_comp _ _ fun _ hx => (hs.smooth _ (ball_subset_ball hd hx)).2.continuousAt
  have hv : Measurable (fun p => velocity F g ((Y p).2 • a) (Y p).1) := by
    unfold velocity Rotation.lift altitude Rotation.slope
    have hx : Measurable (fun p => g (Y p).1 + (Y p).2 • a) := hg.add (hy.snd.smul measurable_const)
    fun_prop
  have hq : Measurable (fun p => F.Q (Y p).1) := by unfold Plane.Q; fun_prop
  unfold point state
  by_cases hn : n = 0
  · simp only [ite_eq_left hn]
    exact hq.prodMk hv
  simp only [ite_eq_right hn]
  apply (section_meas T P n).comp
  exact (hq.sub (Measurable.smul
    (show Measurable (fun p => time τ z ((Y p).2 • a) (Y p).1) from
      ht.add ((hy.snd.smul measurable_const).inner (hy.fst.sub measurable_const))) hv)).prodMk hv

end Flows.Billiards3D.Front.Guard
