import Flows.Billiards3D.Rotation.RotationOrbitCutoff
import Flows.Billiards3D.Transport.TransportComparison
import Flows.Billiards3D.Landing.DiskSumRead

/-! # Remaining observation on the signed label space -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard Motion
local notation "Label" => E2 × ℝ
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a : E2} {δ d L C e t θ M : ℝ} {m ψ : E2 → ℝ} {κ : ℝ → ℝ}
    {hT : T.FiniteHorizon} {G : Phase T → ℝ}

/-- Positions and clocks over the disk. -/
def liftLabel (T : Table) (P : Params) (F : Plane) (τ : E2 → ℝ) (g : E2 → E2)
    (z a : E2) (δ : ℝ) (n : ℕ) (p : Label) (s : ℝ) : (E3 × E3) × ℝ :=
  (Guard.point T P F τ g z a δ n p, arrivalAt T P F τ g z
    ((diskCoord z δ p).2 • a) (diskCoord z δ p).1 n + s)

/-- Remaining observation at a section. -/
def observation (hT : T.FiniteHorizon) (P : Params) (F : Plane) (τ : E2 → ℝ)
    (g : E2 → E2) (z a : E2) (δ : ℝ) (G : Phase T → ℝ) (t : ℝ)
    (n : ℕ) (p : Label) (s : ℝ) :=
  let x := liftLabel T P F τ g z a δ n p s
  arrivalGate P n t x.2 * G ((flow hT).act (t-x.2) (Motion.project hT x.1))

/-- Joint measurability of positions and clocks. -/
theorem liftLabel_meas (hd : δ ≤ d) (hs : Regular (ball z d) τ g L) (n : ℕ) :
    Measurable (Function.uncurry (liftLabel T P F τ g z a δ n)) :=
  ((point_meas hd hs n).comp measurable_fst).prodMk
    (((arrivalAt_meas hd hs n).comp measurable_fst).add measurable_snd)

/-- Measurable remaining observations. -/
theorem observation_meas (hd : δ ≤ d) (hs : Regular (ball z d) τ g L)
    (hg : FlowTest (flow hT) M G) (n : ℕ) :
    Measurable (Function.uncurry (observation hT P F τ g z a δ G t n)) := by
  have hx := liftLabel_meas (T := T) (P := P) (F := F) (a := a) hd hs n
  have hc : Continuous (fun s => arrivalGate P n t s) := by
    by_cases h : n = 0
    · simp [arrivalGate,h,continuous_const]
    simp only [arrivalGate,h,↓reduceIte,EndLocal.ramp]
    fun_prop
  have hm := (flow hT).measurable.comp
    ((measurable_const (a := t) |>.sub hx.snd).prodMk ((project_meas hT).comp hx.fst))
  exact (hc.measurable.comp hx.snd).mul (hg.measurable.comp hm)

/-- Uniform bound independent of the section. -/
theorem observation_bound (hg : FlowTest (flow hT) M G) (n : ℕ) (p : Label) (s : ℝ) :
    |observation hT P F τ g z a δ G t n p s| ≤ 1 := by
  have hc (u : ℝ) : arrivalGate P n t u ∈ Icc (0:ℝ) 1 := by
    unfold arrivalGate
    split
    · exact ⟨zero_le_one,le_rfl⟩
    exact EndLocal.ramp_range _
  unfold observation
  dsimp only
  rw [abs_mul,abs_of_nonneg (hc _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hc _).2).trans (hg.bound _)

end Flows.Billiards3D.Front.Rotation.Transport
