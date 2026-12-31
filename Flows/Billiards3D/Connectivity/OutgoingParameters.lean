import Flows.Billiards3D.GrazingLimits.UniqueMark
import Flows.Billiards3D.FluxCharts.PencilActual
/-! # Radially extended coordinates on one outgoing component -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Passage
open Curvature Pencil
local notation "X" => E3 × E3
variable {T : Table} {x : Positions} {z : Word T} {a : ℕ → Orbit T} {i : ℤ}
  {j : ℕ} {b : Label T} {m : Fin T.k} {u v w : X} {s t : ℝ}

def Ω : Set (X) := {x | 0 < ⟪x.1,x.2⟫}

def out (T : Table) (m : Fin T.k) (x : X) :=
  (T.ctr m 0 + T.radius m • direct x.1, direct x.2)

def clearSide (T : Table) (x : Positions) :=
  ∀ l : ℕ, ∀ c : Label T, ¬ IncomingMark T x l c

def good (T : Table) (m : Fin T.k) :=
  {u ∈ Ω | ∃ (a : ℕ → Orbit T) (x : Positions) (z : Word T),
    Converges a x z ∧ state x 0 = out T m u ∧ (clearSide T x ∨ clearSide T (fun i => x (-i)))}

theorem open_Ω : IsOpen Ω := isOpen_lt continuous_const (continuous_fst.inner continuous_snd)

theorem nonzero (h : u ∈ Ω) : u.1 ≠ 0 ∧ u.2 ≠ 0 := by
  change 0 < ⟪u.1,u.2⟫ at h
  constructor <;> intro e <;> simp [e] at h

theorem out_cont (T : Table) (m : Fin T.k) : ContinuousOn (out T m) Ω := by
  intro u hu
  have h := (direct_diff (nonzero hu).1).continuousAt.comp (continuousAt_fst (p := u))
  have h' := (direct_diff (nonzero hu).2).continuousAt.comp (continuousAt_snd (p := u))
  exact (((continuousAt_const (y := T.ctr m 0)).add (h.const_smul (T.radius m))).prodMk h').continuousWithinAt
end Flows.Billiards3D.Section.Polygon.Passage
end
