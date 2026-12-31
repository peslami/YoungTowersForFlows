module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-! # Transverse area from an alternating form -/

@[expose] public section
open Set
noncomputable section
namespace Flows.Anosov.Passage
variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Transverse area.
Evaluate the absolute volume on the generator and two tangent vectors. -/
def area (V : E [⋀^Fin 3]→ₗ[ℝ] ℝ) (X x y : E) := |V ![X,x,y]|

/-- Addition of a parallel component.
Use alternation to remove a multiple of the first vector. -/
theorem parallel (V : E [⋀^Fin 3]→ₗ[ℝ] ℝ) (v : Fin 3 → E) (i : Fin 3) (hi : i ≠ 0)
    (a s : ℝ) :
    V (Function.update v i (a • v i + s • v 0)) = a * V v := by
  rw [V.map_update_add,V.map_update_smul,V.map_update_smul,V.map_update_self _ hi,
    Function.update_eq_self,smul_zero,add_zero,smul_eq_mul]

/-- Scaling of area.
Combine the two transverse scaling factors in absolute value. -/
theorem area_scale (V : E [⋀^Fin 3]→ₗ[ℝ] ℝ) (X x y : E) (a b s t : ℝ) :
    area V X (a • x + s • X) (b • y + t • X) = |a*b| * area V X x y := by
  have hu : ![X,a • x + s • X,b • y + t • X] =
      Function.update ![X,x,b • y + t • X] 1 (a • x + s • X) := by
    funext i
    fin_cases i <;> rfl
  have hv : ![X,x,b • y + t • X] =
      Function.update ![X,x,y] 2 (b • y + t • X) := by
    funext i
    fin_cases i <;> rfl
  unfold area
  rw [hu]
  have he : V (Function.update ![X,x,b • y + t • X] 1 (a • x + s • X)) =
      a * V ![X,x,b • y + t • X] :=
    parallel V ![X,x,b • y + t • X] 1 (by decide) a s
  rw [he,hv]
  have hh : V (Function.update ![X,x,y] 2 (b • y + t • X)) = b * V ![X,x,y] :=
    parallel V ![X,x,y] 2 (by decide) b t
  rw [hh,← mul_assoc,abs_mul]

end Flows.Anosov.Passage
