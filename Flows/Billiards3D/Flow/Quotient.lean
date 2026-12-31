import Flows.Billiards3D.Flow.Shift
import Flows.Billiards3D.Flow.Flight
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Quotient -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Motion

variable {T : Table} {x y : E3 × E3} {s t : ℝ}


open Volume
local notation "X" => E3 × E3

/-- Integer translations of position with zero velocity increment. -/
def shifts : AddSubgroup X where
  carrier := range fun v => (lattice v, (0 : E3))
  zero_mem' := ⟨0,Prod.ext lattice_zero rfl⟩
  add_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u+v,Prod.ext (lattice_add _ _) (zero_add _).symm⟩
  neg_mem' := by
    rintro _ ⟨u,rfl⟩
    refine ⟨0-u,Prod.ext ?_ (neg_zero.symm)⟩
    change lattice (0 - u) = - lattice u
    rw [lattice_sub,lattice_zero,zero_sub]

/-- Closed shifts. -/
instance closed_shifts : IsClosed (shifts : Set X) := by
  have e : (shifts : Set X) = {x | x.2 = 0} ∩
      ⋂ i, {x | x.1 i ∈ range ((↑) : ℤ → ℝ)} := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨rfl,mem_iInter.mpr fun i => ⟨z i,rfl⟩⟩
    · rintro ⟨h,h'⟩
      choose z hz using (show ∀ i, ∃ n : ℤ, (n:ℝ) = x.1 i from mem_iInter.mp h')
      exact ⟨z,Prod.ext (by ext i; exact hz i) (Eq.symm h)⟩
  rw [e]
  exact (isClosed_eq continuous_snd continuous_const).inter (isClosed_iInter fun i =>
    Real.isClosed_range_intCast.preimage (by fun_prop))

/-- Periodic phase space before restriction to the table. -/
abbrev Ambient := (X) ⧸ shifts

instance : MeasurableSpace Ambient := borel _
instance : BorelSpace Ambient := ⟨rfl⟩

/-- Proj. -/
def proj : X → Ambient := QuotientAddGroup.mk' shifts

/-- Proj shift. -/
theorem proj_shift (v : Fin 3 → ℤ) (x : X) : proj (tshift v x) = proj x := by
  have he : tshift v x = x + (lattice v,0) := Prod.ext rfl (add_zero _).symm
  rw [he]
  apply Eq.symm
  apply QuotientAddGroup.eq.mpr
  rw [neg_add_cancel_left]
  exact ⟨v,rfl⟩

/-- Proj dist. -/
theorem proj_dist (x y : X) : dist (proj x) (proj y) = ⨅ v, dist x (tshift v y) := by
  rw [dist_eq_norm,proj,← map_sub,QuotientAddGroup.mk'_apply,QuotientAddGroup.norm_mk,
    Metric.infDist_eq_iInf]
  have e (v : Fin 3 → ℤ) : dist (x-y) (lattice v,(0:E3)) = dist x (tshift v y) := by
    rw [dist_eq_norm,dist_eq_norm,sub_sub]
    congr 2
    exact Prod.ext rfl (add_zero _)
  apply le_antisymm
  · refine le_ciInf fun v => ciInf_le_of_le ⟨0,forall_mem_range.mpr fun _ => dist_nonneg⟩
      ⟨(lattice v,0),⟨v,rfl⟩⟩ (e v).le
  · refine le_ciInf ?_
    rintro ⟨_,v,rfl⟩
    exact ciInf_le_of_le ⟨0,forall_mem_range.mpr fun _ => dist_nonneg⟩ v (e v).ge

/-- Proj meas. -/
theorem proj_meas : Measurable proj :=
  (show Continuous proj from QuotientAddGroup.continuous_mk).measurable

/-- Same proj. -/
theorem same_proj (h : proj x = proj y) : ∃ v, y = tshift v x := by
  obtain ⟨v,hv⟩ := QuotientAddGroup.eq.mp h
  refine ⟨v,?_⟩
  change (lattice v,(0:E3)) = -x+y at hv
  rw [show tshift v x = x + (lattice v,0) from Prod.ext rfl (add_zero _).symm,hv,
    add_neg_cancel_left]

/-- Take the half-open cell representative. -/
def rep (p : Ambient) : X := reduce p.out

/-- Proj rep. -/
theorem proj_rep (p : Ambient) : proj (rep p) = p := by
  unfold rep
  obtain ⟨v,h⟩ := reduce_shift p.out
  rw [h,proj_shift]
  exact Quotient.out_eq p

/-- Rep proj. -/
theorem rep_proj (x : X) : rep (proj x) = reduce x := by
  have e : proj x = proj (proj x).out := (Quotient.out_eq (proj x)).symm
  obtain ⟨v,h⟩ := same_proj e
  unfold rep
  rw [h,reduce_periodic]

/-- Rep meas. -/
theorem rep_meas : Measurable rep := by
  intro s hs
  have e : rep ⁻¹' s = proj '' (s ∩ {x | reduce x = x}) := by
    ext p
    constructor
    · intro h
      refine ⟨rep p,⟨h,?_⟩,proj_rep p⟩
      change reduce (rep p) = rep p
      rw [← rep_proj,proj_rep]
    · rintro ⟨x,⟨hx,h⟩,rfl⟩
      rwa [mem_preimage,rep_proj,show reduce x = x from h]
  rw [e]
  refine (hs.inter (measurableSet_eq_fun measurable_reduce measurable_id)).image_of_measurable_injOn
    proj_meas ?_
  intro x hx y hy h
  exact (show reduce x = x from hx.2).symm.trans ((rep_proj x).symm.trans
    ((congrArg rep h).trans ((rep_proj y).trans hy.2)))

end Flows.Billiards3D.Motion
