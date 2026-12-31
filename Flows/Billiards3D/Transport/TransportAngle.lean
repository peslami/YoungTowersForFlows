import Flows.Billiards3D.Transport.TransportOffset

/-! # The cutoff on a transverse section -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x : X} {σ r t : ℝ} {initial : Bool}
    {K : Set J} {a : J} {n : E3}

/-- Correction to the position under an angular variation. -/
def advance (r : ℝ) (n : E3) (x : X) (w : E3) :=
  (r*⟪w,n⟫)*⟪x.2,n⟫⁻¹

/-- Derivative of the cutoff measured on the section. -/
def cutAngle (T : Table) (P : Params) (σ r : ℝ) (n : E3) (x : X) (w : E3) :=
  fderiv ℝ (globalCut T P σ) x (advance r n x w • x.2,w)

/-- Derivative of the section cutoff. -/
theorem cutAngle_bound (ha : T.Adm P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ r : ℝ} {n : E3} {x : X} {w : E3},
      σ ∈ Ioc (0:ℝ) (1/2) → ‖x.2‖ = 1 → ⟪w,x.2⟫ = 0 → ‖n‖ = 1 →
      σ ≤ ⟪x.2,n⟫ → |r| ≤ P.sf → |cutAngle T P σ r n x w| ≤ C*‖w‖/σ := by
  obtain ⟨C,hC,h⟩ := global_deriv ha (le_refl (0:ℝ))
  have hsf := P.sf_pos
  refine ⟨C*(1+P.sf),by positivity,?_⟩
  intro σ r n x w hs hp hw hn hi hr
  obtain ⟨V,hv,hu,hd⟩ := unit_curve hp hw
  let v := advance r n x w
  have hv' : |v| ≤ (1+P.sf)*‖w‖/σ := by
    rw [show v = _ from (div_eq_mul_inv (r*⟪w,n⟫) ⟪x.2,n⟫).symm,
      abs_div,abs_mul,abs_of_pos (hs.1.trans_le hi)]
    refine div_le_div₀ (by positivity) ?_ hs.1 hi
    exact mul_le_mul (hr.trans (le_add_of_nonneg_left zero_le_one))
      (by simpa [hn] using abs_real_inner_le_norm w n) (abs_nonneg _) (by positivity)
  have hq := hasDerivAt_const (0:ℝ) x.1
  have ht : HasDerivAt (fun t : ℝ => t*v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const v
  have hb := (h hs hu hq hd ht (by simp; positivity)
    (le_mul_of_one_le_left (norm_nonneg _) (by linarith)) hv' (by simp)).2
  have hg := (global_smooth ha hp hs).differentiableAt (by simp)
  have ht' := (hq.add (ht.smul hd)).prodMk hd
  have he : DifferentiableAt ℝ (globalCut T P σ) (x.1 + ((0:ℝ)*v) • V 0,V 0) := by
    simpa [hv] using hg
  have hz := (he.hasFDerivAt.comp_hasDerivAt 0 ht').deriv
  simp only [flow0,zero_mul,zero_smul,zero_add,add_zero,hv] at hz hb
  rw [← mul_assoc] at hb
  erw [hz] at hb
  exact hb

end Flows.Billiards3D.Front.Rotation.Transport
