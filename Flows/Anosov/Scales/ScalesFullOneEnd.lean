module

public import Flows.Anosov.Scales.VisitsCoreImproper

/-! # Circuit estimates on the full stable interval -/

@[expose] public section
open Set Metric Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M}

/-- Full stable interval.
Apply the uniform integral comparison before subdivision. -/
theorem full_one_end (P : Parameters A) (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b →
      ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hf : Carries P h 0) {U : Passage.Box A} (hU : U ∈ P.s)
    {I : Set ℝ} (hi : I ⊆ ball (0:ℝ) U.r)
    {c d p q : ℝ} (hcd : c < d) (hpq : p < q)
    (hj : Icc c d ⊆ ball (0:ℝ) U.r) (hk : Icc p q ⊆ Icc c d)
    {χ : M → ℝ} (hs : tsupport χ ⊆ U.core) {D : ℝ} (hD : 0 ≤ D) :
    let F := Visits.signed (divergence h) 0 true
    let X := fun p => (U.b p).1.1
    let Z := X '' (tsupport χ ∩ {p | improper A F p ≤ ENNReal.ofReal D})
    OneEnd U I Z c d p q P.α := by
  intro F X Z
  obtain ⟨σ,hσ,hg⟩ := one_end_of_carries P h hd hf
  apply one_end_of_short hi hj hcd hpq hk P.interval.le hσ
  intro s t hst hsub hw
  obtain ⟨_,_,hh⟩ := divergence_holder h hd
  have hF := signed_holder hh 0 true
  have hy := left_mem_Icc.mpr hst.le
  have hy' := inner_labels U (hj (hsub hy))
  obtain ⟨C,hC,hc⟩ := core_improper zero_lt_one hF hy' 0
  obtain ⟨T,_,hT⟩ := disk_bound U 0
  refine hg U hU I Z hi s t s t hst hst (hsub.trans hj) Subset.rfl hw (C*D)
    (mul_nonneg hC.le hD) T ?_
  rintro x ⟨z,⟨hz,hz'⟩,rfl⟩
  have hx : X z ∈ labels U := by
    have hu : U.b z ∈ ball (0:Coordinates) U.r := (hs hz).2
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq] at hu
    exact inner_labels U (max_lt_iff.mp (max_lt_iff.mp hu).1).1
  refine ⟨s,hy,0+(outer_origin U).u (X z) s,hT _ hx _ hy',?_⟩
  rw [← A.add,ENNReal.ofReal_mul hC.le]
  exact (hc z (hs hz)).trans (mul_le_mul_right hz' _)

end Flows.Anosov.Scales
