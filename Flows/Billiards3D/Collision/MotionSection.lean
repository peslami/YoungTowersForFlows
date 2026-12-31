import Flows.Billiards3D.Flow.Phase
import Flows.Billiards3D.Collision.Collision

/-! # MotionSection -/

open Billiard3D Billiard3D.Table MeasureTheory Set
noncomputable section
namespace Flows.Billiards3D.Motion
open Collision
local notation "X" => E3 × E3

variable {T : Table} {P : Params} {L : ℝ} {x y : X} (hT : T.FiniteHorizon)

/-- The section and its first return on the periodic model.
Values away from the section are immaterial. -/
def sectionSet (P : Params) := project hT '' T.Sigma P.sf
/-- Section map. -/
def sectionMap (P : Params) (p : Phase T) := project hT (T.Fb P.sf (lift p))
/-- Section measure. -/
def sectionMeasure (P : Params) := (T.muFlat P.sf).map (project hT)

/-- Proj le. -/
theorem proj_le (hx : x ∈ physical T) (hy : y ∈ physical T) :
    dist (project hT x) (project hT y) ≤ ‖x-y‖ := by
  rw [project_dist hT _ hx _ hy,← dist_eq_norm]
  refine ciInf_le_of_le ⟨0,forall_mem_range.mpr fun _ => dist_nonneg⟩ 0 ?_
  simp [tshift,lattice_zero]

/-- Section map meas. -/
theorem sectionMap_meas (P : Params) : Measurable (sectionMap hT P) :=
  (project_meas hT).comp (((flow_meas T).comp
    (measurable_const.prodMk measurable_id)).comp (measurable_F.comp (lift_meas T)))

/-- Map project. -/
theorem map_project (hx : x ∈ T.Sigma P.sf) :
    sectionMap hT P (project hT x) = project hT (T.Fb P.sf x) := by
  obtain ⟨v,hv⟩ := Volume.reduce_shift x
  have hm := physical_omega (sigma_subset_Omega P.sf_pos.le hx)
  rw [sectionMap,lift,project_val hT hm,rep_proj,hv,Fb_tshift,project_shift]

/-- The periodic return represents every iterate, including zero. -/
theorem iterate_project (ha : T.Adm P) (hx : x ∈ T.Sigma P.sf) (n : ℕ) :
    (sectionMap hT P)^[n] (project hT x) = project hT ((T.Fb P.sf)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    exact map_project hT (Fb_iterate_mem hT ha.const.sep P.sf_pos P.sf_lt_τmin hx n)

/-- Section set iff. -/
theorem sectionSet_iff (ha : T.Adm P) (p : Phase T) :
    p ∈ sectionSet hT P ↔ lift p ∈ T.Sigma P.sf := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨v,hv⟩ := Volume.reduce_shift u
    rw [lift,project_val hT (physical_omega (sigma_subset_Omega P.sf_pos.le hu)),rep_proj,hv]
    exact (mem_sigma_tshift ha v u).mpr hu
  exact fun h => ⟨_,h,project_lift hT p⟩

/-- Section set meas. -/
theorem sectionSet_meas (ha : T.Adm P) : MeasurableSet (sectionSet hT P) := by
  rw [show sectionSet hT P = lift ⁻¹' T.Sigma P.sf from Set.ext (sectionSet_iff hT ha)]
  exact ha.measurableSet_sigma.preimage (lift_meas T)

/-- The two section bounds used in the Lipschitz norm.
No control on values outside the section is required. -/
structure Test (P : Params) (f : Phase T → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  bound : ∀ p ∈ sectionSet hT P, |f p| ≤ L
  lip : ∀ p ∈ sectionSet hT P, ∀ q ∈ sectionSet hT P, |f p - f q| ≤ L * dist p q

variable {hT} {f : Phase T → ℝ}

/-- Pullback preserves the Lipschitz bound and gives a periodic function. -/
theorem Test.pull (h : Test hT P f L) : SectionTest T P (f ∘ project hT) L := by
  refine ⟨fun v x _ => congrArg f (project_shift hT v x),fun x hx => h.bound _ ⟨x,hx,rfl⟩,?_⟩
  intro x hx y hy
  exact (h.lip _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩).trans (mul_le_mul_of_nonneg_left
    (proj_le hT (physical_omega (sigma_subset_Omega P.sf_pos.le hx))
      (physical_omega (sigma_subset_Omega P.sf_pos.le hy))) h.nonneg)

/-- Extend. -/
theorem Test.extend (h : Test hT P f L) (ha : T.Adm P) :
    Measurable ((sectionSet hT P).indicator f) := by
  have he : (sectionSet hT P).indicator f =
      ((T.Sigma P.sf).indicator (f ∘ project hT)) ∘ lift := by
    funext p
    by_cases hp : p ∈ sectionSet hT P
    · rw [indicator_of_mem hp,Function.comp_apply,
        indicator_of_mem ((sectionSet_iff hT ha p).mp hp),Function.comp_apply,project_lift]
    rw [indicator_of_notMem hp,Function.comp_apply,
      indicator_of_notMem (mt (sectionSet_iff hT ha p).mpr hp)]
  rw [he]
  exact (h.pull.extend ha).1.comp (lift_meas T)

/-- Integration after return on the actual section. -/
theorem Test.integral (h : Test hT P f L) (ha : T.Adm P) {ν : Measure X}
    (hν : ∀ᵐ x ∂ν, x ∈ T.Sigma P.sf) (n : ℕ) :
    (∫ p, f ((sectionMap hT P)^[n] p) ∂ν.map (project hT)) =
    ∫ x, (f ∘ project hT) ((T.Fb P.sf)^[n] x) ∂ν := by
  let g := (sectionSet hT P).indicator f
  have hg : Measurable g := h.extend ha
  have hp := (sectionMap_meas hT P).iterate n
  have he : ∀ᵐ x ∂ν, (sectionMap hT P)^[n] (project hT x) ∈ sectionSet hT P := by
    filter_upwards [hν] with x hx
    exact ⟨_,Fb_iterate_mem hT ha.const.sep P.sf_pos P.sf_lt_τmin hx n,(iterate_project hT ha hx n).symm⟩
  have h' : ∀ᵐ p ∂ν.map (project hT), (sectionMap hT P)^[n] p ∈ sectionSet hT P :=
    (ae_map_iff (project_meas hT).aemeasurable ((sectionSet_meas hT ha).preimage hp)).mpr he
  calc
    _ = ∫ p, g ((sectionMap hT P)^[n] p) ∂ν.map (project hT) :=
      integral_congr_ae (h'.mono fun _ hx => (indicator_of_mem hx f).symm)
    _ = ∫ x, g ((sectionMap hT P)^[n] (project hT x)) ∂ν :=
      integral_map (project_meas hT).aemeasurable (hg.comp hp).aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [he,hν] with x hx hy
      dsimp only [g,Function.comp_apply]
      rw [indicator_of_mem hx,iterate_project hT ha hy]


variable {w : WParams} {k N : ℕ} {D B C θ : ℝ}

/-- Class zero on the periodic section. The class constants
precede the measure, section test and return count. -/
theorem projected_decay (hT : T.FiniteHorizon) (h : T.Setup P w k D B N)
    (hd : ClassDecay T P w B N 1 C θ) {ν : Measure X} (hν : ν ∈ T.cls P w B N 0)
    (hf : Test hT P f L) (n : ℕ) :
    |∫ p, f ((sectionMap hT P)^[n] p) ∂ν.map (project hT) -
      ∫ p, f p ∂sectionMeasure hT P| ≤ C * θ ^ n * L := by
  have hμ := ae_muFlat_sigma (T := T) h.adm.const.sep P.sf_lt_τmin
  have e : (∫ p, f p ∂sectionMeasure hT P) =
      ∫ x, (f ∘ project hT) x ∂T.muFlat P.sf := hf.integral h.adm hμ 0
  rw [hf.integral h.adm hν.2.1 n,e]
  exact equi_zero h hd hν hf.pull n

end Flows.Billiards3D.Motion
