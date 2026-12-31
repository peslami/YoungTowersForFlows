import Billiard3D.FirstEncounter.TangencyMassCore
import Flows.Billiards3D.Exchange.Band

/-! # Estimates for the measure of tangency slabs

Adapted from Billiard3D, `Billiard3D/Setting/SingularMeasure.lean`,
`Table.muFlat_cthickening_sing` (Apache License 2.0).
This version estimates arbitrary measurable sets of lines
satisfying the given slab and radius bounds -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table}

open Motion
namespace Cutoff

local notation "X" => E3 × E3
variable {c : TableConst} {x y : X} {s A : ℝ}
open scoped ENNReal

/-- The normalized section measure of a bounded family of
tangency slabs is at most linear in the width. The radius bound and
the coefficient are fixed before the width and the tested set. -/
theorem flux (hc : T.IsConst c) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → ∀ E : Set X, MeasurableSet E →
      (∀ x ∈ physical T, x ∈ E → ∃ (j : Fin T.k) (z : Fin 3 → ℤ),
        ‖x.1 - T.ctr j z‖ ≤ R c ∧ |tanH (T.ctr j z) (T.radius j) x| ≤ A*s) →
      T.muFlat c.sf E ≤ ENNReal.ofReal (C*s) := by
  classical
  let F (i : Fin T.k) := (T.finite_near (T.ctr i 0)
    (fun _ => T.radius i + c.sf + R c)).toFinset
  let K := (T.cellMeasure univ)⁻¹ * ∑' i : Fin T.k,
    ((F i).card : ℝ≥0∞) * (ENNReal.ofReal (3*A) * volK * area univ)
  have hK : K ≠ ∞ := by
    unfold K
    rw [tsum_fintype]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (cell_ne_zero hc.finiteHorizon))
      (ENNReal.sum_ne_top.2 ?_)
    exact fun i _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top volK_lt_top.ne) (measure_ne_top _ _))
  refine ⟨K.toReal+1,by positivity,?_⟩
  intro s hs E hE he
  have hsf : c.sf < c.τmin := by unfold TableConst.sf; linarith [c.τmin_pos]
  have hpre := (continuous_flow0 c.sf).measurable hE
  have key (i : Fin T.k) : T.outO (i,0) (flow0 c.sf ⁻¹' E) ≤
      ((F i).card : ℝ≥0∞) * (ENNReal.ofReal (3*(A*s)) * volK * area univ) := by
    have incl : ∀ᵐ x ∂T.outO (i,0), x ∈ flow0 c.sf ⁻¹' E →
        x ∈ ⋃ b ∈ F i, {x | |tanH (T.ctr b.1 b.2) (T.radius b.1) x| ≤ A*s} := by
      filter_upwards [ae_outO (T := T) (i,0)] with x hx hx'
      have hv : ‖x.2‖ = 1 := hx.1.1
      have hm := sigma_subset_Omega c.sf_pos.le (show flow0 c.sf x ∈ T.Sigma c.sf from
        hc.sep.flow0_mem_sigma hsf (MPos_subset_M hx.1))
      obtain ⟨j,z,hb,hh⟩ := he _ (physical_omega hm) hx'
      have hb' : (j,z) ∈ F i := by
        unfold F
        rw [Set.Finite.mem_toFinset]
        change ‖T.ctr i 0 - T.ctr j z‖ ≤ T.radius i + c.sf + R c
        have hq : ‖x.1 - (flow0 c.sf x).1‖ = c.sf := by
          change ‖x.1 - (x.1 + c.sf • x.2)‖ = _
          rw [sub_add_cancel_left,norm_neg,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_pos c.sf_pos]
        have hi : ‖T.ctr i 0 - x.1‖ = T.radius i := (norm_sub_rev _ _).trans hx.2
        exact (norm_sub_le_norm_sub_add_norm_sub _ (flow0 c.sf x).1 _).trans
          (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ x.1 _).trans (add_le_add hi.le hq.le)) hb)
      rw [tanH_flow0 hv] at hh
      exact mem_iUnion₂.mpr ⟨(j,z),hb',hh⟩
    refine (measure_mono_ae incl).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ _ fun b _ =>
      outMeasure_tanH_le (T.radius_pos i) (T.ctr b.1 b.2) (T.radius b.1) (mul_pos hA hs)).trans ?_
    rw [nsmul_eq_mul]
  have total : T.mu (flow0 c.sf ⁻¹' E) ≤ K * ENNReal.ofReal s := by
    unfold K
    rw [← lintegral_indicator_one hpre, lintegral_mu, mul_assoc, ← ENNReal.tsum_mul_right]
    refine mul_le_mul_right (tsum_le_tsum fun i => ?_) _
    rw [lintegral_indicator_one hpre]
    refine (key i).trans (le_of_eq ?_)
    rw [← mul_assoc 3 A s, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3*A)]
    ring
  rw [muFlat_apply hc.sep hsf hE,ENNReal.ofReal_mul (by positivity)]
  refine total.trans (mul_le_mul_left ?_ _)
  rw [← ENNReal.ofReal_toReal hK]
  exact ENNReal.ofReal_le_ofReal (by simp)

end Cutoff
end Flows.Billiards3D.Section
