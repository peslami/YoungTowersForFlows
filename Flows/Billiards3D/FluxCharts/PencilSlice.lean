import Flows.Billiards3D.FluxCharts.PencilBranch

/-! # A fixed slicing direction on a neighborhood of the incident branch -/
open Billiard3D Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Pencil
local notation "X" => E3 × E3
variable {x v : X} {n p q y : E3} {r t l : ℝ}

variable {F G : Frame} {z : Plane × Plane} {a c : E3} {ρ : ℝ} {b : Bool} {w : Walls}

def axis (i : Fin 2) : Plane × Plane := (0,EuclideanSpace.single i 1)

theorem axis_lower {D : (Plane × Plane) →L[ℝ] ℝ} {v : Plane} (hl : 0 < l) (hr : 0 < r)
    (hv : ‖v‖ ≤ 6) (hd : 2*l*r ≤ D (0,v)) :
    ∃ i : Fin 2, l*r/12 < |D (axis i)| := by
  let e (i : Fin 2) : Plane := EuclideanSpace.single i 1
  have he : ((0,v) : Plane × Plane) = ∑ i : Fin 2, ⟪v,e i⟫ • axis i := by
    apply Prod.ext
    · simp [Fin.sum_univ_two,axis]
    · ext i
      fin_cases i <;> simp [Fin.sum_univ_two,axis,e,EuclideanSpace.inner_single_right]
  by_contra! h
  have hb (i : Fin 2) : ⟪v,e i⟫ * D (axis i) ≤ 6 * (l*r/12) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have hq : |⟪v,e i⟫| ≤ 6 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      simpa [e] using (show ‖v‖ * 1 ≤ 6 by simpa using hv)
    exact mul_le_mul hq (h i) (abs_nonneg _) (by norm_num)
  rw [he,Fin.sum_univ_two,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hd
  linarith only [hd,hb 0,hb 1,mul_pos hl hr]

/-- The axis may depend on the limiting contact. The lower bound does
not depend on the number of preceding ordinary collisions. -/
theorem sheet_axis (hz : ‖z.2‖ ≤ 1) (hl : 0 < l)
    (h : Regular l w (start F G a ρ b z))
    (ht : l ≤ -tanS c (route w (start F G a ρ b z))) (hr : 0 < r)
    (hg : sheet F G a ρ b w c r z = 0) :
    ∃ i : Fin 2, ∀ᶠ z' in 𝓝 z, DifferentiableAt ℝ (sheet F G a ρ b w c r) z' ∧
      l*r/12 ≤ |fderiv ℝ (sheet F G a ρ b w c r) z' (axis i)| := by
  obtain ⟨hc,v,hv,hd⟩ := sheet_gradient hz hl h ht hr hg
  obtain ⟨i,hi⟩ := axis_lower hl hr hv hd
  have ha : ContinuousAt (fun z' => |fderiv ℝ (sheet F G a ρ b w c r) z' (axis i)|) z :=
    ((hc.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).abs
  refine ⟨i,?_⟩
  filter_upwards [ha.eventually (lt_mem_nhds hi)] with z' hz'
  refine ⟨?_,le_of_lt hz'⟩
  by_contra hn
  have hh : l*r/12 < |fderiv ℝ (sheet F G a ρ b w c r) z' (axis i)| := hz'
  rw [fderiv_zero_of_not_differentiableAt hn,zero_apply,abs_zero] at hh
  exact (by positivity : 0 < l*r/12).not_ge hh.le

end Flows.Billiards3D.Section.Polygon.Pencil
end
