import Flows.Billiards3D.Tiles.JoinIncrementCircuit
import Flows.Billiards3D.Tiles.TileSubsquare

/-! # Subsquare tests for the four restrictions -/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u x v : Plane} {b w : ℝ}

/-- The two selected past squares are subsquares. -/
theorem opposite_subsquare (u : Plane) (hb : 0 < b) :
    Subsquare u b u (b/10) ∧ Subsquare u b (opposite u b) (b/10) := by
  refine ⟨fun i => ⟨le_rfl, by linarith only [hb]⟩,?_⟩
  intro i
  change u i ≤ (if i = 0 then u i+9*b/10 else u i) ∧
    (if i = 0 then u i+9*b/10 else u i) + b/10 ≤ u i+b
  split <;> constructor <;> linarith only [hb]

/-- A subsquare inside each forward fiber. -/
theorem increment_inside (hw : 0 < w) (hs : 4*w ≤ b) (hx : x ∈ square u b) :
    ∃ p : Plane, Subsquare u b p (w/100) ∧
      ∀ t ∈ square p (w/100), increment u b w x t := by
  have hd (i : Fin 2) : minIncrement w i ∈ Icc 0 w := by
    unfold minIncrement
    split <;> simp [hw.le]
  choose a h₁ h₂ h₃ using fun i => toward_inside (hx i) hw hs (hd i)
  exact ⟨WithLp.toLp 2 a,fun i => ⟨h₁ i,h₂ i⟩,fun t ht i => h₃ i (t i) (ht i)⟩

/-- A subsquare containing each reverse fiber. -/
theorem increment_reverse (u t : Plane) (hw : 0 < w) (hs : 4*w ≤ b) :
    ∃ p : Plane, Subsquare u b p (4*w) ∧
      ∀ x ∈ square u b, increment u b w x t → x ∈ square p (4*w) := by
  have hd (i : Fin 2) : minIncrement w i ∈ Icc 0 w := by
    unfold minIncrement
    split <;> simp [hw.le]
  choose a h₁ h₂ h₃ using fun i => toward_reverse (u:=u i) (t:=t i) hw hs (hd i)
  exact ⟨WithLp.toLp 2 a,fun i => ⟨h₁ i,h₂ i⟩,fun x hx ht i => h₃ i _ (hx i) (ht i)⟩

end Flows.Billiards3D.Section
