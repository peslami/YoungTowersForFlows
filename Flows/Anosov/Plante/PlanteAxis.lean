module

public import Flows.Anosov.Plante.PlanteComponents
public import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-! # Stable and unstable axes -/

@[expose] public section
open Set Filter Metric AffineMap
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral

/-- Contracting direction.
Choose the stable or unstable line of the return. -/
inductive Axis
  | stable
  | unstable

section
open Axis

/-- Coordinate unit vector.
Use the unit vector along the chosen axis. -/
def Axis.unit : Axis → ℝ × ℝ
  | stable => (0,1)
  | unstable => (1,0)

/-- Signed iterate.
Use forward time for the stable line and backward time for the unstable line. -/
def Axis.step : Axis → ℕ → ℤ
  | stable, n => n
  | unstable, n => -(n : ℤ)

/-- Transverse coordinate.
Read the coordinate constant on plaques in the chosen direction. -/
def Axis.label : Axis → (ℝ × ℝ) → ℝ
  | stable => Prod.fst
  | unstable => Prod.snd

/-- Unit length.
Compute in the maximum norm. -/
theorem Axis.dist_unit (a : Axis) : ‖a.unit‖ = 1 := by
  cases a <;> simp [unit,Prod.norm_def]

/-- Parallel vectors.
Resolve a vector with zero transverse component along the unit vector. -/
theorem Axis.parallel (a : Axis) {v : ℝ × ℝ} (h : a.label v = 0) :
    ∃ r : ℝ, v = r • a.unit ∧ ‖v‖ = |r| := by
  have aux {r : ℝ} (he : v = r • a.unit) : ‖v‖ = |r| := by
    rw [he,norm_smul,dist_unit,mul_one,Real.norm_eq_abs]
  cases a
  · have he : v = v.2 • stable.unit := Prod.ext (by simpa [unit] using (show v.1 = 0 from h)) (by simp [unit])
    exact ⟨_,he,aux he⟩
  have he : v = v.1 • unstable.unit := Prod.ext (by simp [unit]) (by simpa [unit] using (show v.2 = 0 from h))
  exact ⟨_,he,aux he⟩

/-- Derivative of the transverse coordinate.
Select the corresponding component of a vector derivative. -/
theorem Axis.project (a : Axis) {f : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f w t) : HasDerivAt (a.label ∘ f) (a.label w) t := by
  cases a
  · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf
  exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf

end

variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
section
open Transverse
variable (d e : G.Transverse) (n : ℤ) {u v : ℝ × ℝ}

/-- Preservation of the chosen axis.
Apply diagonality of the derivative. -/
theorem Transverse.axis_deriv (a : Axis) (hu : u ∈ d.domain)
    (hv : G.moveInt n (d.point u) ∈ e.chart.source) (hw : a.label v = 0) :
    a.label (fderiv ℝ (d.transition e n) u v) = 0 := by
  cases a
  · exact (d.diagonal e n hu hv v).1 hw
  exact (d.diagonal e n hu hv v).2 hw

/-- Derivative along a coordinate segment.
Compose with the affine parametrization. -/
theorem Transverse.along (t : ℝ) (hu : lineMap u v t ∈ d.domain)
    (hv : G.moveInt n (d.point (lineMap u v t)) ∈ e.chart.source) :
    HasDerivAt (d.transition e n ∘ lineMap u v)
      (fderiv ℝ (d.transition e n) (lineMap u v t) (v-u)) t :=
  ((d.regular e n hu hv).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
    hasDerivAt_lineMap

/-- Constant label along a segment.
The transverse derivative vanishes along the entire segment. -/
theorem Transverse.along_constant (a : Axis) (hs : a.label u = a.label v)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, lineMap u v t ∈ d.domain)
    (he : ∀ t ∈ Icc (0:ℝ) 1, G.moveInt n (d.point (lineMap u v t)) ∈ e.chart.source) :
    a.label (d.transition e n u) = a.label (d.transition e n v) := by
  have h : a.label (v-u) = 0 := by
    cases a <;> exact sub_eq_zero.mpr hs.symm
  have h₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (a.label ∘ d.transition e n ∘ lineMap u v) 0 (Icc 0 1) t := by
    have ha := a.project (d.along e n t (hd t ht) (he t ht))
    rw [d.axis_deriv e n a (hd t ht) (he t ht) h] at ha
    exact ha.hasDerivWithinAt
  have h₂ := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    h₁ (fun _ _ => le_rfl) (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  simpa [sub_eq_zero] using h₂

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
