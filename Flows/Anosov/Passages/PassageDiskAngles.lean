module

public import Flows.Anosov.Passages.PassageDiskAxis

/-! # Slope bounds on the transverse disk -/

@[expose] public section
open Set Filter Manifold
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal Flow.Adapted Charts
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b d : Chart M} {p : M} {η h : ℝ} {z : ℝ × ℝ}

/-- Disjoint cones.
Use alignment of the projections of the strong directions. -/
theorem aligned_cones (ha : Aligned A b A.stable A.unstable p)
    (v : TangentSpace I₃ p) (hn : plane A b p v ≠ 0) :
    (v ∈ A.stable p → |(plane A b p v).2| < |(plane A b p v).1|) ∧
    (v ∈ A.unstable p → |(plane A b p v).1| < |(plane A b p v).2|) := by
  have hv : v ≠ 0 := fun e => hn (e ▸ map_zero (plane A b p))
  have hl := A.len_pos p hv
  have hm : A.len p ((A.len p v)⁻¹ • v) = 1 := by
    rw [A.len_smul,abs_of_pos (inv_pos.mpr hl),inv_mul_cancel₀ hl.ne']
  constructor
  · intro h
    obtain ⟨h₁,_,h₂⟩ := ha.2.2.1 _ ((A.stable p).smul_mem _ h) hm
    simp only [map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul] at h₁ h₂
    exact lt_of_mul_lt_mul_left (h₂.trans ((by norm_num : (1:ℝ)/4 < 3/4).trans h₁))
      (abs_nonneg _)
  intro h
  obtain ⟨h₁,_,h₂⟩ := ha.2.2.2 _ ((A.unstable p).smul_mem _ h) hm
  simp only [map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul] at h₁ h₂
  exact lt_of_mul_lt_mul_left (h₂.trans ((by norm_num : (1:ℝ)/4 < 3/4).trans h₁))
    (abs_nonneg _)

/-- Ratio in a cone.
Bound the ratio of the smaller component to the larger one. -/
theorem small_ratio {x y : ℝ} (h : |x| < |y|) : y ≠ 0 ∧ |x/y| < 1 := by
  have hy := (abs_nonneg x).trans_lt h
  exact ⟨abs_pos.mp hy,by rw [abs_div]; exact (div_lt_one hy).mpr h⟩

/-- Regularity of the slope.
Divide the components where the denominator remains nonzero. -/
theorem slope_ratio {V : ℝ × ℝ → ℝ × ℝ} (hV : HolderDerivative η V z)
    (he : 0 < η) (he' : η ≤ 1) (hn : (V z).1 ≠ 0) :
    HolderDerivative η (fun w => (V w).2/(V w).1) z := by
  have hf : ContDiffAt ℝ 2 (fun v : ℝ × ℝ => v.2/v.1) (V z) :=
    contDiffAt_snd.div contDiffAt_fst hn
  exact (HolderDerivative.of_two he.le he' hf).comp (f := V) hV he.le

/-- Regularity of the reciprocal slope.
Exchange the two components before division. -/
theorem inverse_ratio {V : ℝ × ℝ → ℝ × ℝ} (hV : HolderDerivative η V z)
    (he : 0 < η) (he' : η ≤ 1) (hn : (V z).2 ≠ 0) :
    HolderDerivative η (fun w => (V w).1/(V w).2) z := by
  have hf : ContDiffAt ℝ 2 (fun v : ℝ × ℝ => v.1/v.2) (V z) :=
    contDiffAt_fst.div contDiffAt_snd hn
  exact (HolderDerivative.of_two he.le he' hf).comp (f := V) hV he.le

end Flows.Anosov.Passage
