import Flows.Billiards3D.Rotation.RotationSurface

/-! # Free flight margins and initial pairs on round charts -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {T : Table} {P : Params} {O : E3 ≃ₗᵢ[ℝ] E3}
  {z u v y : E2} {d e t h l r L κ A C B : ℝ} {q p : E2 → E3}

open Billiard3D.Table

/-- Clear. -/
def Clear (T : Table) (P : Params) (x : E3 × E3) :=
  ∀ s : ℝ, |s| ≤ P.sf → ∀ i z, T.radius i < ‖x.1+s • x.2-T.ctr i z‖

/-- Ready. -/
theorem ready {W : StdGraph} (ha : ∀ u ∈ W.D, Clear T P (W.phase u)) :
    W.InConfig T ∧ T.IsReady P.toTableConst W := by
  have H (u) (hu : u ∈ W.D) (i z) : T.radius i < ‖W.pos u-T.ctr i z‖ := by
    simpa [StdGraph.phase] using ha u hu 0 (by simpa using P.sf_pos.le) i z
  refine ⟨fun u hu => mem_config_iff.mpr (fun i z => (H u hu i z).le),?_,?_,?_⟩
  · rintro u hu ⟨i,z,hi,_⟩
    exact (H u hu i z).ne' hi
  · intro u hu i z s hi
    by_contra! hs
    have h := ha u hu (-s) (by rw [abs_neg,abs_of_pos hi.1]; exact hs.le) i z
    rw [neg_smul,← smul_neg] at h
    exact h.ne' hi.2.1
  · rintro u hu ⟨hc,ht⟩
    obtain ⟨i,z,hi⟩ := isCol_tau1 hc
    exact (ha u hu _ (by rw [abs_of_pos hi.1]; exact ht) i z).ne' hi.2.1

/-- BoundaryFactor. -/
def boundaryFactor := (Measure.hausdorffMeasure 1).real (sphere (0:E2) 1) / Real.pi

open scoped Pointwise

/-- Disk. -/
def disk (O : E3 ≃ₗᵢ[ℝ] E3) (q : E2 → E3) (z : E2) (d r : ℝ) : StdPair :=
  ⟨graph O q z d r, fun _ => (volume.real (ball (0:E2) r))⁻¹⟩

/-- Normalized. -/
theorem normalized {ℓ : StdPair} (hr : 0 < r) (hd : ℓ.D = ball 0 r)
    (hf : ℓ.ρ = fun _ => (volume.real (ball (0:E2) r))⁻¹) :
    ℓ.ρ ∈ P.densities ℓ.toStdGraph := by
  have hv : 0 < volume.real (ball (0:E2) r) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne
  rw [hf]
  refine ⟨continuousOn_const,fun _ _ => inv_pos.mpr hv,fun u _ v _ => ?_,?_⟩
  · rw [div_self (inv_pos.mpr hv).ne',Real.one_le_exp_iff]
    have := P.c_pos
    positivity
  · rw [hd,setIntegral_const,smul_eq_mul,mul_inv_cancel₀ hv.ne']

/-- Round boundary. -/
theorem round_boundary {ℓ : StdPair} (hp : P.IsGenStdPair ℓ) (hr : 0 < r)
    (hd : ℓ.D = ball 0 r) (hf : ℓ.ρ = fun _ => (volume.real (ball (0:E2) r))⁻¹) :
    ℓ.bdry = boundaryFactor/r := by
  have he (x) (hx : x ∈ frontier ℓ.D) : ℓ.ρbar x = (volume.real (ball (0:E2) r))⁻¹ := by
    have hm := frontier_subset_closure hx
    have := mem_closure_iff_nhdsWithin_neBot.mp hm
    have hl := hp.tendsto_ρbar hm
    rw [hf] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  change (∫ x in frontier ℓ.D, ℓ.ρbar x ∂(Measure.hausdorffMeasure 1)) = _
  rw [setIntegral_congr_fun isClosed_frontier.measurableSet he,setIntegral_const,smul_eq_mul,
    hd,frontier_ball _ hr.ne',volume_real_ball _ hr]
  have eq : sphere (0:E2) r = r • sphere (0:E2) 1 := by
    rw [_root_.smul_sphere r _ zero_le_one,smul_zero,Real.norm_eq_abs,abs_of_pos hr,mul_one]
  rw [eq,Measure.real,Measure.hausdorffMeasure_smul₀ zero_le_one hr.ne',boundaryFactor,Measure.real]
  simp [Real.norm_eq_abs,abs_of_pos hr]
  field_simp

namespace Surface
variable (a : Surface P q p z d L) (ho : O e3 = p z)
include a ho

/-- Position bound. -/
theorem position_bound (hr : r ≤ L*d/4) (hy : y ∈ ball (0:E2) r) :
    ‖(graph O q z d r).pos y-q z‖ ≤ 2*r := by
  have he := a.cover ho (ball_subset_closedBall (ball_subset_ball hr hy))
  rw [graph_pos he]
  have h1 := a.transverse ho (mem_ball_self a.radius) (back_mem he).1
  rw [(back_mem he).2,show coord O q z z = 0 by simp [coord],sub_zero] at h1
  linarith [mem_ball_zero_iff.mp hy]

/-- Initial pair. -/
theorem initial_pair (hr : 0 < r) (hr' : r ≤ L*d/4) (hs : r ≤ P.δ/4)
    (hb : ∀ u ∈ ball z d, Clear T P (q u,p u))
    (hk : (graph O q z d r).holderNorm P.γ (graph O q z d r).B ≤ ENNReal.ofReal P.Z) :
    let m := disk O q z d r
    P.IsInitialPairOf T m ∧ T.IsReady P.toTableConst m.toStdGraph ∧
      m.bdry = boundaryFactor/r ∧
      ∀ y ∈ m.D, m.phase y = (q (backCoord O q z d y),p (backCoord O q z d y)) := by
  intro m
  have h1 (y) (hy : y ∈ m.D) := a.cover ho (ball_subset_closedBall (ball_subset_ball hr' hy))
  have h2 (y) (hy : y ∈ m.D) : m.phase y = (q (backCoord O q z d y),p (backCoord O q z d y)) :=
    a.chart_phase ho (h1 y hy)
  have h3 : m.leaf ⊆ (fun u => (q u,p u)) '' ball z d := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,(back_mem (h1 y hy)).1,(h2 y hy).symm⟩
  obtain ⟨hc,hd⟩ := ready (T := T) (P := P) (W := m.toStdGraph) (by
    intro y hy
    rw [h2 _ hy]
    exact hb _ (back_mem (h1 y hy)).1)
  have hg : P.IsGraph P.aplus m.toStdGraph := by
    refine ⟨admissible_ball hr,?_,noSlits_ball hr,mem_ball_self hr,?_,(a.centered ho r).1,
      (a.centered ho r).2,⟨P.δ/2,half_lt_self P.δ_pos,fun y hy => ?_⟩,hk,
      fun _ hu _ hv => a.cone.1 _ (h3 hu) _ (h3 hv),
      fun _ hu _ hv => a.cone.2 _ (h3 hu) _ (h3 hv)⟩
    · have := (convex_ball (0:E2) r).contractibleSpace ⟨0,mem_ball_self hr⟩
      exact (inferInstance : SimplyConnectedSpace (ball (0:E2) r))
    · exact fun y hy => a.chart_two ho
        (a.cover ho (closedBall_subset_closedBall hr' (closure_ball_subset_closedBall hy)))
    · exact (a.position_bound ho hr' hy).trans (by linarith)
  have hp : P.IsInitialPair m := ⟨hg,normalized hr rfl rfl⟩
  exact ⟨⟨hp,hc⟩,hd,round_boundary hp.isStdPair.toIsGenStdPair hr rfl rfl,h2⟩

end Surface

end Flows.Billiards3D.Front.Rotation
