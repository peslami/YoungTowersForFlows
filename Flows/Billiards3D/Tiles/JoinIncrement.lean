import Flows.Billiards3D.Tiles.JoinDirection

/-! # The measurable relation of prescribed coordinate increments -/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u x v : Plane} {b w : ℝ}

/-- Two directed increments.
In coordinate zero the absolute increment is between w and 1.01w.
In coordinate one it is between zero and 0.01w. -/
def minIncrement (w : ℝ) (i : Fin 2) := if i = 0 then w else 0

/-- Increment. -/
def increment (u : Plane) (b w : ℝ) (x t : Plane) :=
  ∀ i, toward (u i) b w (minIncrement w i) (x i) (t i)

/-- Measurability of the increment relation. -/
theorem increment_meas {F : X → Plane} (hf : Measurable F) (u : Plane) (b w : ℝ) :
    MeasurableSet {p : X × X | increment u b w (F p.1) (F p.2)} := by
  unfold increment
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hx : Measurable (fun p : X × X => F p.1 i) :=
    (PiLp.continuous_apply 2 _ i).measurable.comp (hf.comp measurable_fst)
  have hy : Measurable (fun p : X × X => F p.2 i) :=
    (PiLp.continuous_apply 2 _ i).measurable.comp (hf.comp measurable_snd)
  exact ((measurableSet_le hx measurable_const).inter ((hy.sub hx) measurableSet_Icc)).union
    ((measurableSet_lt measurable_const hx).inter ((hx.sub hy) measurableSet_Icc))

/-- The first coordinate dominates the increment.
The bound on the distance gives the terminal pair condition of H5. -/
theorem increment_estimate {t : Plane} (hw : 0 < w) (h : increment u b w x t) :
    w ≤ |t 0-x 0| ∧ |t 1-x 1| ≤ w/100 ∧ dist x t ≤ 2*w := by
  have hx : |t 0-x 0| ∈ Icc w (w+w/100) := toward_abs hw.le (h 0)
  have hy : |t 1-x 1| ∈ Icc 0 (0+w/100) := toward_abs le_rfl (h 1)
  have hz : |t 1-x 1| ≤ w/100 := by simpa only [zero_add] using hy.2
  refine ⟨hx.1,hz,?_⟩
  rw [dist_comm,EuclideanSpace.dist_eq,Fin.sum_univ_two,Real.sqrt_le_iff,
    Real.dist_eq,Real.dist_eq]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx.2 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hz 2
  exact ⟨by positivity,by nlinarith only [h₁,h₂,sq_nonneg w]⟩

end Flows.Billiards3D.Section
