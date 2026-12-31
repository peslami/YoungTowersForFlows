import Flows.Billiards3D.Transport.TransportClosed

/-! # Common parameters and the retained disks -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open History Guard Angular
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3

namespace Disk
variable {D : Disk} {k : ℕ} {p : Label}

/-- Uniform constants for the derivative estimates.
The table and the collision section retain their original parameters.
The auxiliary parameters only reduce the lower curvature estimate and
enlarge the upper bound to include the initial plane. -/
structure Bounds where
  T : Table
  P : Params
  Q : Params
  K : ℝ
  M : ℝ
  C : ℝ
  L : ℝ
  adm : T.Adm P
  sf : Q.sf = P.sf
  time : Q.τmax = P.τmax
  lower : Q.a ≤ P.a
  upper : P.sf⁻¹ ≤ Q.Z
  nonneg : 0 ≤ K ∧ 0 ≤ M ∧ 0 ≤ C ∧ 0 ≤ L

/-- Uniform geometric hypotheses for a disk. -/
structure Ready (D : Disk) (U : Bounds) : Prop where
  table : D.T = U.T
  params : D.P = U.P
  radius : D.δ ∈ Ioc (0:ℝ) (1/4)
  aperture : D.e ∈ Ioc (0:ℝ) D.δ
  tilt : ‖D.a‖ ≤ D.e
  decay : D.θ ∈ Ioo (0:ℝ) 1
  small : width D.δ D.e D.θ 0 ≤ min (1/2) (D.P.κ^2)
  narrow : width D.δ D.e D.θ 0 ≤ (D.P.κ⁻¹)^2
  margin : ∃ ε : ℝ, 0 < ε ∧ OrbitMargin D.T D.P D.F D.τ D.g D.z D.δ D.e ε
  regular : Regular (ball D.z D.δ) D.τ D.g U.L
  charts : D.Atlas U.K U.M U.C
  initial : ∀ p : Label, p.1 ∈ ball D.z D.δ → p.2 ∈ Ioo (0:ℝ) 1 →
    D.jet 0 p ∈ coneSet U.Q

/-- Retained history in the open label domain. -/
def live (D : Disk) (k : ℕ) :=
  retained D.T D.P D.F D.τ D.g D.z D.a D.δ D.e D.θ k

variable {U : Bounds}

/-- Actual table and section. -/
theorem Ready.adm (h : D.Ready U) : D.T.Adm D.P := by rw [h.table,h.params]; exact U.adm

/-- Intermediate directions are strictly inside the cone of tilts. -/
theorem Ready.inside (h : D.Ready U) (hl : p.2 ∈ Ioo (0:ℝ) 1) : ‖p.2 • D.a‖ < D.e := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hl.1]
  exact (mul_le_mul_of_nonneg_left h.tilt hl.1.le).trans_lt
    (mul_lt_of_lt_one_left h.aperture.1 hl.2)

/-- Regularity up to the edge of the retained set. -/
theorem Ready.smooth (h : D.Ready U) (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (hc : p ∈ closure (D.live k)) : D.SmoothAt k p := by
  obtain ⟨_,hε,hgeo⟩ := h.margin
  exact History.smooth h.adm h.radius.1 h.aperture.1 h.decay h.small hε hgeo h.regular hc hu
    (h.inside hl)

/-- Uniform geometric data at every section. -/
theorem Ready.cone (h : D.Ready U) (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (hc : p ∈ closure (D.live k)) : D.jet k p ∈ coneSet U.Q := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · exact h.initial p hu hl
  exact h.charts.cone h.adm U.nonneg.2.1 hl hu hk (h.smooth hu hl hc)
    (by rw [h.params]; exact U.lower) (by rw [h.params]; exact U.upper)

end Disk
end Flows.Billiards3D.Front.Rotation.Transport
