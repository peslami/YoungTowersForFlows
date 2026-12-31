import Billiard3D.Setting.FlatSection
import Billiard3D.Setting.MildTangency

/-! # The shifted collision section and bilateral itineraries -/

open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table}

/-- The fixed section offset. -/
def offset (T : Table) : ℝ := sInf {t | ∃ x ∈ T.M, T.HasCol x ∧ t = T.tau1 x} / 4

/-- A bilateral regular orbit of the table.
The stored points are the outgoing collision states in a common lift.
Open flights exclude all intervening tangencies. -/
structure Orbit (T : Table) where
  col : ℤ → E3 × E3
  outgoing : ∀ i, col i ∈ T.MPos
  hit : ∀ i, T.HasCol (col i)
  clear : ∀ i, T.NoTang (col i)
  step : ∀ i, T.F (col i) = col (i+1)

/-- Position and velocity in the shifted section. -/
def Orbit.atSection (w : Orbit T) (i : ℤ) := T.flow (offset T) (w.col i)

/-- Length. -/
def Orbit.length (w : Orbit T) (i : ℤ) := T.tau1 (w.col i)

/-- Agreement on an interval of collision indices.
The same lattice translation is used for the entire interval. -/
def Agree (w w' : Orbit T) (A : Set ℤ) : Prop :=
  ∃ v : Fin 3 → ℤ, ∀ i ∈ A, ∃ j u,
    ‖(w.col i).1 - T.ctr j u‖ = T.radius j ∧
    ‖(w'.col i).1 - T.ctr j (u+v)‖ = T.radius j

/-- Alignment times.
The sign of the backwards sum is the opposite of the forward sign.
The contraction clause requires convergence in each case. -/
def diff (w w' : Orbit T) (i : ℤ) := w'.length i - w.length i

/-- Forward. -/
def forward (w w' : Orbit T) (n : ℕ) :=
  ∑' i : ℕ, diff w w' ((n:ℤ)+i)

/-- Backward. -/
def backward (w w' : Orbit T) (n : ℕ) :=
  -(∑' i : ℕ, diff w w' (-(n:ℤ)-i-1))

end Flows.Billiards3D.Section
