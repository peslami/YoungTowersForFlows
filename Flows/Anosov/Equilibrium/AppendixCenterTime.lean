module

public import Flows.Anosov.Equilibrium.AppendixUniformUnits
public import Flows.Anosov.Equilibrium.AppendixLabelChart

/-! # Correcting the height on a strong center arc -/

@[expose] public section
open Set Manifold Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Relative Visits Transverse
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} {x : ℝ}

/-- Height at a fixed stable label on an open label interval.
The closed label interval has room on both sides inside the coordinate domain. -/
theorem horizontal_time {y : ℝ} (hy : y ∈ labels U) :
    ∃ r > 2*U.r, ∀ x ∈ Ioo (-r) r, ((x,y),(0:ℝ)) ∈ U.b.target ∧
      ContDiffAt ℝ 1 (fun z => (outer_origin U).u z y) x ∧
      HasDerivAt (fun z => (outer_origin U).u z y) (-(A.coefficients U.b).P x y) x := by
  obtain ⟨r,s,t,hr,hs,ht,he⟩ := U.adapted.1
  have hys := labels_target U (0,y) ⟨Metric.mem_closedBall_self (by linarith [U.pos]),hy⟩
  rw [he] at hys
  let I := Ioo (-r) r
  have hz : (0:ℝ) ∈ I := ⟨neg_lt_zero.mpr hr,hr⟩
  have hi (z : ℝ × ℝ) (h : z ∈ I ×ˢ ({y} : Set ℝ)) : (z,(0:ℝ)) ∈ U.b.target := by
    rw [he]
    have hx : z.2 = y := h.2
    exact ⟨⟨h.1,by rw [hx]; exact hys.1.2⟩,neg_lt_zero.mpr ht,ht⟩
  have hc := U.adapted.continuous_coefficients hi
  have hp : ContinuousOn (fun z => (A.coefficients U.b).P z y) I :=
    hc.first.comp (f := fun z => (z,y)) (continuousOn_id.prodMk continuousOn_const)
      (fun _ h => ⟨h,rfl⟩)
  let f := fun z => (outer_origin U).u z y
  have hf : f = fun z => (0 - ∫ w in (0:ℝ)..y, (A.coefficients U.b).Q 0 w) - ∫ w in (0:ℝ)..z, (A.coefficients U.b).P w y := by
    funext z
    change (A.coefficients U.b).unstableOrigin 0 0 0 z y = _
    rfl
  have hd (z : ℝ) (hz' : z ∈ I) : HasDerivAt f (-(A.coefficients U.b).P z y) z := by
    rw [hf]
    apply HasDerivAt.const_sub _
    apply intervalIntegral.integral_hasDerivAt_right _
      (hp.stronglyMeasurableAtFilter isOpen_Ioo z hz') (hp.continuousAt (isOpen_Ioo.mem_nhds hz'))
    exact (hp.mono (OrdConnected.uIcc_subset (s := I) ordConnected_Ioo hz hz')).intervalIntegrable
  have hu : UniqueDiffOn ℝ I := isOpen_Ioo.uniqueDiffOn
  have hg : ContDiffOn ℝ 1 f I := by
    rw [contDiffOn_one_iff_derivWithin hu]
    exact ⟨fun z h => (hd z h).differentiableAt.differentiableWithinAt,
      hp.neg.congr fun z h => (hd z h).hasDerivWithinAt.derivWithin (hu z h)⟩
  have hw : 2*U.r ∈ labels U := by
    rw [labels,Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_pos (by linarith [U.pos])]
  have hdisk := labels_target U (2*U.r,0) ⟨hw,Metric.mem_closedBall_self (by linarith [U.pos])⟩
  rw [he] at hdisk
  exact ⟨r,hdisk.1.1.2,fun z h => ⟨hi (z,y) ⟨h,rfl⟩,hg.contDiffAt (isOpen_Ioo.mem_nhds h),
    hd z h⟩⟩

/-- Height on an open label interval.
The closed label interval has room on both sides inside the coordinate domain. -/
theorem center_time (U : Passage.Box A) :
    ∃ r > 2*U.r, ∀ x ∈ Ioo (-r) r, ((x,(0:ℝ)),(0:ℝ)) ∈ U.b.target ∧
      ContDiffAt ℝ 1 (fun z => (outer_origin U).u z 0) x ∧
      HasDerivAt (fun z => (outer_origin U).u z 0) (-(A.coefficients U.b).P x 0) x := by
  exact horizontal_time (U := U) (y := 0) (Metric.mem_closedBall_self (by linarith [U.pos]))

end Flows.Anosov.Flow
