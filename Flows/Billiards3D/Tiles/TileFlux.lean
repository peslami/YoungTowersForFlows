import Flows.Billiards3D.Tiles.TilePairIntegral

/-! # TileFlux -/

open Billiard3D Real MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.PairFrame
variable (F : PairFrame)

/-- Both projection cosines exceed one half.
The physical cosine is at most one. -/
theorem component_bounds {x : E3 × E3} (hx : x ∈ F.cap) :
    ENNReal.ofReal (1/4) ≤ F.weight x ∧ F.weight x ≤ 1 ∧
    ENNReal.ofReal ⟪x.2,F.r⁻¹ • (x.1-F.o)⟫ ≤ 1 := by
  obtain ⟨⟨ha,hb,_⟩,hq,hv⟩ := hx
  have hr := F.pos
  have hn : ‖F.r⁻¹ • (x.1-F.o)‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),hq,inv_mul_cancel₀ hr.ne']
  have h₁ : 1/2 ≤ ⟪F.q.v,F.r⁻¹ • (x.1-F.o)⟫ := by
    rw [real_inner_smul_right,le_inv_mul_iff₀ hr]
    linarith only [ha]
  have h₂ : ENNReal.ofReal ⟪F.v.v,x.2⟫ ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((real_inner_le_norm _ _).trans_eq (by rw [F.v.unit,hv,one_mul]))
  have h₃ : F.q.component F.o F.r x.1 ≤ 1 := by
    rw [Frame.component,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((real_inner_le_norm _ _).trans_eq (by rw [F.q.unit,hn,one_mul]))
  refine ⟨?_,(mul_le_mul' h₂ h₃).trans_eq (one_mul _),?_⟩
  · rw [show (1:ℝ)/4 = 1/2*(1/2) by norm_num, ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hb.le) (ENNReal.ofReal_le_ofReal h₁)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((real_inner_le_norm _ _).trans_eq (by rw [hv,hn,one_mul]))

/-- Compare the physical flux density and the
product of component cosines on a patch separated from tangencies. -/
theorem flux_bounds {x : E3 × E3} {δ : ℝ} (hx : x ∈ F.cap)
    (hd : δ ≤ ⟪x.2,F.r⁻¹ • (x.1-F.o)⟫) :
    ENNReal.ofReal δ * F.weight x ≤ ENNReal.ofReal ⟪x.2,F.r⁻¹ • (x.1-F.o)⟫ ∧
    ENNReal.ofReal ⟪x.2,F.r⁻¹ • (x.1-F.o)⟫ ≤ 4 * F.weight x := by
  obtain ⟨ha,hb,hc⟩ := F.component_bounds hx
  refine ⟨(mul_le_mul' (ENNReal.ofReal_le_ofReal hd) hb).trans_eq (mul_one _),
    hc.trans (le_trans ?_ (mul_le_mul_right ha 4))⟩
  rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

end Flows.Billiards3D.Section.PairFrame
