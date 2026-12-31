import Flows.Billiards3D.Tiles.JoinSquareBounds
import Flows.Billiards3D.Tiles.JoinTriples

/-! # Forward and reverse masses with one common scale -/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u x v : Plane} {b w : ℝ}

variable {F : X → Plane} {δ c D : ℝ}

/-- Relation and two constants for the future measure.
The mass threshold depends on the side and the increment. The
domination factor is independent of both. -/
def stepsOf (F : X → Plane) (u : Plane) (b w : ℝ) :=
  {p : X × X | increment u b w (F p.1) (F p.2)}

/-- Threshold. -/
def threshold (μ : Measure X) (c w b : ℝ) :=
  ENNReal.ofReal (c * (w/100/b)^2) * μ univ

/-- Factor. -/
def factor (c D : ℝ) := 160000*D/c

/-- Lower bound for the forward fiber mass. -/
theorem SquareBounds.forward (h : SquareBounds μ F u b δ c D) (hw : 0 < w)
    (hs : 4*w ≤ b) (hd : δ ≤ w) :
    ∀ᵐ x ∂μ, threshold μ c w b ≤ μ (Prod.mk x ⁻¹' stepsOf F u b w) := by
  filter_upwards [h.inside] with x hx
  obtain ⟨p,hp,hi⟩ := increment_inside hw hs hx
  have hm := (h.bounds p (w/100) (by linarith only [hw,hd]) hp).1
  exact hm.trans (measure_mono fun t ht => hi _ ht)

/-- Upper bound for the reverse fiber mass. -/
theorem SquareBounds.reverse (h : SquareBounds μ F u b δ c D) (hw : 0 < w)
    (hs : 4*w ≤ b) (hd : δ ≤ w) (hc : 0 < c) (t : X) :
    μ ((fun x => (x,t)) ⁻¹' stepsOf F u b w) ≤
      ENNReal.ofReal (factor c D) * threshold μ c w b := by
  obtain ⟨p,hp,hi⟩ := increment_reverse u (F t) hw hs
  have hm := (h.bounds p (4*w) (by linarith only [hw,hd]) hp).2
  have he : D*(4*w/b)^2 = factor c D * (c*(w/100/b)^2) := by
    unfold factor
    field_simp
    ring
  rw [he, ENNReal.ofReal_mul' (by positivity), mul_assoc] at hm
  refine le_trans (measure_mono_ae ?_) hm
  filter_upwards [h.inside] with x hx
  exact fun ht => hi _ hx ht

end Flows.Billiards3D.Section
