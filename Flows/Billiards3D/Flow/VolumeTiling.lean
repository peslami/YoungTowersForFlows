import Flows.Billiards3D.Flow.VolumeLines

/-! # VolumeTiling -/

open Set Filter Topology MeasureTheory Metric Billiard3D Billiard3D.Table
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Volume
local notation "Ω" => E3 × E3
local notation "Λ" => Measure.prod (volume : Measure E3) area
variable {T : Table}

local notation "Ob" => Fin T.k × (Fin 3 → ℤ)

/-- The lifted free region and the obstacle surfaces. -/
def free (T : Table) := {x : Ω | x.1 ∉ T.scatterers}
/-- Walls. -/
def walls (T : Table) := ⋃ a : Fin T.k × (Fin 3 → ℤ), T.onO a

/-- Free meas. -/
theorem free_meas (T : Table) : MeasurableSet (free T) := by
  have h : MeasurableSet T.scatterers := MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => measurableSet_closedBall
  exact measurable_fst h.compl

/-- No walls. -/
theorem no_walls (T : Table) :
    ∀ᵐ y ∂lineMeasure, ∀ᵐ t : ℝ, flow0 t y ∉ walls T := by
  have hm : MeasurableSet (walls T) := MeasurableSet.iUnion measurableSet_onO
  have hz : Λ (walls T) = 0 := by
    apply measure_iUnion_null
    intro a
    have hn : ∀ᵐ q ∂(volume : Measure E3), q ∉ sphere (T.ctr a.1 a.2) (T.radius a.1) := by
      rw [ae_iff]
      simp only [not_not,Set.ofPred_mem_eq]
      exact Measure.addHaar_sphere volume (T.ctr a.1 a.2) (T.radius a.1)
    have hq : ∀ᵐ x ∂Λ, x ∉ T.onO a := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn] with x hx
      exact fun h => hx (mem_sphere_iff_norm.mpr h)
    simpa using ae_iff.mp hq
  have hh := lines ((measurable_const (a := (1:ℝ≥0∞))).indicator hm)
  rw [lintegral_indicator hm,setLIntegral_const,hz,mul_zero] at hh
  have hi : Measurable (Function.uncurry (fun y t =>
      (walls T).indicator (fun _ => (1:ℝ≥0∞)) (flow0 t y))) :=
    (measurable_const.indicator hm).comp straight_meas
  filter_upwards [(lintegral_eq_zero_iff (Measurable.lintegral_prod_right hi)).mp hh] with y hy
  have h' : Measurable (fun t => (walls T).indicator (fun _ => (1:ℝ≥0∞)) (flow0 t y)) :=
    hi.comp measurable_prodMk_left
  filter_upwards [(lintegral_eq_zero_iff h').mp hy] with t ht
  intro h
  rw [indicator_of_mem h] at ht
  exact one_ne_zero ht

/-- Covering. -/
theorem covering (hT : T.FiniteHorizon) {y : Ω} {t : ℝ} (hp : ‖y.2‖ = 1)
    (hw : flow0 t y ∉ walls T) (hf : flow0 t y ∈ free T) :
    ∃ a, y ∈ T.meetsO a ∧ t ∈ segment T a y := by
  let x := negLine (flow0 t y)
  have hx : x ∈ T.Omega := by
    refine ⟨fun h => hf (interior_subset h),by simp [x,negLine,flow0,hp],?_⟩
    exact fun i z h => (hw (mem_iUnion.mpr ⟨(i,z),h⟩)).elim
  obtain ⟨i,z,hz⟩ := isCol_tau1 (hasCol_of_finiteHorizon hT hx)
  let a : Ob := (i,z)
  have h₁ := hz.2.1
  have h₂ := hz.2.2
  unfold x at h₁ h₂
  rw [backward_position] at h₁ h₂
  change ⟪-y.2,_⟫ < 0 at h₂
  rw [inner_neg_left,neg_neg_iff_pos] at h₂
  obtain ⟨hy,he⟩ := exit_time (a := a) hp h₁ h₂
  refine ⟨a,hy,?_⟩
  change t ∈ Ioo (leave T a y) (leave T a y + T.tau1 (T.exitO a y))
  change leave T a y = t - T.tau1 x at he
  have hr : negLine (flow0 (T.tau1 x) x) = T.exitO a y := by
    change _ = flow0 (leave T a y) y
    rw [he]
    exact Prod.ext (backward_position y t _) (neg_neg _)
  have hh := hasCol_of_finiteHorizon hT (M_subset_Omega (MPos_subset_M (exitO_mem hp hy)))
  obtain ⟨j,v,hv⟩ := isCol_tau1 hh
  have hle : T.tau1 x ≤ T.tau1 (T.exitO a y) := by
    by_contra! h
    have he' := hv.2.1
    have he'' := hv.2.2
    have hp' := hv.1
    generalize T.tau1 (T.exitO a y) = s at he' he'' h hp'
    rw [← hr,backward_position] at he' he''
    have hk := contact_tangent hx (sub_pos.mpr h)
      (fun hc => by linarith [hc.2,hp']) he'
    change ⟪-x.2,_⟫ < 0 at he''
    rw [inner_neg_left,hk] at he''
    simp at he''
  have hne : T.tau1 x ≠ T.tau1 (T.exitO a y) := by
    intro h
    have hc := hv.2.1
    rw [← h,← hr,backward_position,sub_self,zero_smul,add_zero] at hc
    exact hw (mem_iUnion.mpr ⟨(j,v),hc⟩)
  constructor <;> linarith [hz.1,hle.lt_of_ne hne]

/-- The open flights cover free points with multiplicity one. -/
theorem tile_sum (hT : T.FiniteHorizon) {y : Ω} {t : ℝ} (hp : ‖y.2‖ = 1)
    (hw : flow0 t y ∉ walls T) (f : Ω → ℝ≥0∞) :
    (∑' a : Ob, (T.meetsO a).indicator
      (fun z => (segment T a z).indicator (fun s => f (flow0 s z)) t) y) =
      (free T).indicator f (flow0 t y) := by
  by_cases hf : flow0 t y ∈ free T
  · obtain ⟨a,ha,ht⟩ := covering hT hp hw hf
    rw [tsum_eq_single a,indicator_of_mem hf,indicator_of_mem ha,indicator_of_mem ht]
    intro b hne
    by_cases hb : y ∈ T.meetsO b
    · rw [indicator_of_mem hb]
      apply indicator_of_notMem
      intro hs
      obtain ⟨h₁,h₂,_⟩ := past_hit hp ha ht
      obtain ⟨h₃,h₄,_⟩ := past_hit hp hb hs
      rw [← h₂] at h₁
      rw [← h₄] at h₃
      exact hne (onO_unique (x := flow0 (T.tau1 (negLine (flow0 t y))) (negLine (flow0 t y)))
        h₃.2.1 h₁.2.1)
    exact indicator_of_notMem hb _
  rw [indicator_of_notMem hf,tsum_eq_zero_iff]
  intro a
  by_cases ha : y ∈ T.meetsO a
  · rw [indicator_of_mem ha]
    apply indicator_of_notMem
    intro hs
    have hc := (past_hit hp ha hs).2.2
    have hx : (flow0 t y).1 ∈ T.scatterers := not_not.mp hf
    obtain ⟨i,z,hz⟩ := mem_iUnion₂.mp hx
    have hh := mem_closedBall_iff_norm.mp hz
    exact hw (mem_iUnion.mpr ⟨(i,z),le_antisymm hh (mem_config_iff.mp hc i z)⟩)
  exact indicator_of_notMem ha _

end Flows.Billiards3D.Volume
