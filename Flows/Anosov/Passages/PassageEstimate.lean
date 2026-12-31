module

public import Flows.Anosov.Passages.PassageInverseFlight

/-! # Regularity of the scalar derivatives -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Passage
open Flow Flows.Anosov.Charts
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {V : Volume M} {η m H : ℝ}

/-- Estimate on an overlap.
Compare a coefficient with the same value read at a nearer point. -/
def Estimate (η m H : ℝ) (U W : Box A) (a : Bool) : Prop :=
  let k := fun z => coefficient a (fderiv ℝ (flight A U.b W.b 1) z)
  ∀ z ∈ U.overlap W, m ≤ |k z| ∧
    ∀ w ∈ U.overlap W, ∀ y, k y = k w → |k z-k w| ≤ H * dist z y ^ η

/-- Uniform estimate on a compact overlap.
Use the local Hölder estimate near the first point and uniform bounds elsewhere. -/
theorem estimate_flight (he : 0 < η) (he' : η ≤ 1)
    (U W : Box A) (hu : ∀ p ∈ U.outerBox, ChartRegular η U.b p)
    (hw : ∀ p ∈ W.outerBox, ChartRegular η W.b p) (a : Bool) :
    ∃ m H : ℝ, 0 < m ∧ 0 ≤ H ∧ Estimate η m H U W a := by
  let F := flight A U.b W.b 1
  let k := fun z => coefficient a (fderiv ℝ F z)
  by_cases hn : (U.overlap W).Nonempty
  swap
  · exact ⟨1,0,one_pos,le_rfl,fun z hz => False.elim (hn ⟨z,hz⟩)⟩
  have hk := U.compact_overlap W
  have hf : ∀ z ∈ U.overlap W, HolderDerivative η F z := by
    rintro _ ⟨p,hp,rfl⟩
    exact regular_flight U.adapted hp.1.1 (hu p hp.1) (hw _ hp.2) he.le he'
  have hc : ContinuousOn (fun z => |k z|) (U.overlap W) := by
    intro z hz
    have hd := (hf z hz).1.continuousAt_fderiv one_ne_zero
    cases a
    · exact (hd.clm_apply continuousAt_const).fst.snd.abs.continuousWithinAt
    exact (hd.clm_apply continuousAt_const).fst.fst.abs.continuousWithinAt
  obtain ⟨u,hu',hm⟩ := hk.exists_isMinOn hn hc
  obtain ⟨v,_,hM⟩ := hk.exists_isMaxOn hn hc
  obtain ⟨δ,C,hδ,hC,hs⟩ := modulus hk hn hf
  refine ⟨|k u|,max C (2*|k v|/δ^η),flight_nonzero U.adapted W.adapted (U.overlap_domain W hu') a,hC.trans (le_max_left _ _),?_⟩
  intro z hz
  refine ⟨hm hz,?_⟩
  intro w hw' y hy
  rcases le_total (dist z y) δ with hl|hl
  · rw [← hy]
    exact (coefficient_dist a _ _).trans ((hs z hz y hl).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hb : |k z-k w| ≤ 2*|k v| := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hM hz) (hM hw'))
  exact hb.trans ((div_le_iff₀ (rpow_pos_of_pos hδ η)).mp (le_max_right _ _) |>.trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow hδ.le hl he.le) (hC.trans (le_max_left _ _))))

end Flows.Anosov.Passage
