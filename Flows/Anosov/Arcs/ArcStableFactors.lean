module

public import Flows.Anosov.Arcs.ArcBox
public import Flows.Anosov.Arcs.ArcFactor

/-! # Uniform stable factors near every label -/

@[expose] public section
open Flows.Framework
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Arcs
variable {M : Type} [MetricSpace M] [MeasurableSpace M]
    {P : BorelFlow M}

theorem Factor.mono {μ : Measure ℝ} {f : ℝ → ℝ} {C D : ℝ} (hf : Factor μ f C)
    (hd : C ≤ D) : Factor μ f D :=
  ⟨hf.continuous,hf.nonneg,fun x => (hf.size x).trans hd,fun x y =>
    (hf.lip x y).trans (mul_le_mul_of_nonneg_right hd dist_nonneg),hf.integrable,hf.mass⟩

/-- Stable factors near all labels.
A finite cover by neighborhoods of interior labels also covers both
endpoints. Each selected factor integrates to one against the same
stable marginal. The union of their supports stays inside the interval. -/
theorem stable_factors (b : Box P) {r : ℝ} (hr : 0 < r) :
    ∃ (S : Set ℝ) (C : ℝ), IsCompact S ∧ S ⊆ interior b.J ∧ 0 < C ∧
      ∀ v ∈ b.J, ∃ f : ℝ → ℝ, Factor b.σ f C ∧ Function.support f ⊆ S ∩ ball v r := by
  classical
  let : IsFiniteMeasure b.σ := ⟨by rw [b.stableMass]; exact ENNReal.one_lt_top⟩
  have hJ := b.stableCompact
  have hc := b.stableConnected
  obtain ⟨_,_,_,_,_,_,_,_,hm⟩ := b.stableBounds
  have hv (z : interior b.J) : ∃ (K : Set ℝ) (C : ℝ) (f : ℝ → ℝ),
      IsCompact K ∧ K ⊆ interior b.J ∧ 0 < C ∧ Factor b.σ f C ∧
      Function.support f ⊆ K ∩ ball z.val (r/2) := by
    obtain ⟨a,ha,hs⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds z.property)
    let d := min a (min 1 (r/2))
    have hd : 0 < d := lt_min ha (lt_min one_pos (half_pos hr))
    have hi : closedBall z.val d ⊆ interior b.J := (closedBall_subset_closedBall
      (min_le_left _ _)).trans hs
    have hu : closedBall z.val (d/2) ⊆ b.J :=
      (closedBall_subset_closedBall (half_le_self hd.le)).trans (hi.trans interior_subset)
    have hb := (hm _ b.J (convex_closedBall z.val (d/2)).ordConnected hc hu Subset.rfl
      ⟨z.val,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (half_pos hd))⟩).1
    obtain ⟨f,hf,hk⟩ := normalized_factor b.σ hd ((min_le_right _ _).trans (min_le_left _ _))
      hb le_rfl
    exact ⟨_,_,f,isCompact_closedBall _ _,hi,by positivity,hf,
      subset_inter (hk.trans ball_subset_closedBall)
        (hk.trans (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))))⟩
  choose K C f hk hi hp hf hw using hv
  have hh : b.J ⊆ ⋃ z : interior b.J, ball z.val (r/2) := by
    intro v hv
    have hc' : v ∈ closure (interior b.J) := by
      rw [(convex_iff_ordConnected.mpr hc).closure_interior_eq_closure_of_nonempty_interior b.stableWidth]
      exact subset_closure hv
    obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp hc' (r/2) (half_pos hr)
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball.mpr hd⟩
  obtain ⟨s,hs⟩ := hJ.elim_finite_subcover _ (fun _ => isOpen_ball) hh
  obtain ⟨z,hz⟩ := b.stableWidth
  obtain ⟨w,hw',_⟩ := mem_iUnion₂.mp (hs (interior_subset hz))
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image s C ⟨w,hw'⟩
  refine ⟨⋃ z ∈ s, K z,C u,s.isCompact_biUnion (fun z _ => hk z),
    iUnion₂_subset (fun z _ => hi z),hp u,?_⟩
  intro v hv
  obtain ⟨z,hz,hv'⟩ := mem_iUnion₂.mp (hs hv)
  refine ⟨f z,(hf z).mono (hu _ hz),?_⟩
  intro y hy
  have h := hw z hy
  exact ⟨mem_iUnion₂.mpr ⟨z,hz,h.1⟩,mem_ball.mpr (by
    linarith [dist_triangle_right y v z.val,mem_ball.mp h.2,mem_ball.mp hv'])⟩

/-- The stable factor leaves a uniform height margin.
All shifts on its support have magnitude less than one quarter of
the box height. -/
theorem stable_cutoffs (b : Box P) :
    ∃ (S : Set ℝ) (C : ℝ), IsCompact S ∧ S ⊆ interior b.J ∧ 0 < C ∧
      ∀ v ∈ b.J, ∃ f : ℝ → ℝ, Factor b.σ f C ∧ Function.support f ⊆ S ∧
        ∀ x : ℝ, ∀ y ∈ Function.support f, |b.D (x,y) - b.D (x,v)| < b.h/4 := by
  obtain ⟨C,η,_,_,hη,_,⟨_,_,h⟩,_⟩ := b.shifts
  have hc : ContinuousAt (fun r : ℝ => C * r ^ η) 0 :=
    (continuous_const.mul (Real.continuous_rpow_const hη.1.le)).continuousAt
  have hu : C * (0:ℝ) ^ η < b.h/4 := by
    rw [Real.zero_rpow hη.1.ne',mul_zero]
    exact div_pos b.height (by norm_num)
  obtain ⟨r,hr,hδ⟩ := Metric.mem_nhds_iff.mp (hc.eventually (gt_mem_nhds hu))
  obtain ⟨S,D,hS,hi,hD,hh⟩ := stable_factors b hr
  refine ⟨S,D,hS,hi,hD,?_⟩
  intro v hv
  obtain ⟨f,hf,hs⟩ := hh v hv
  refine ⟨f,hf,hs.trans inter_subset_left,?_⟩
  intro x y hy
  rw [← Real.norm_eq_abs]
  refine (h (x,y) (x,v)).trans_lt (hδ ?_)
  rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,Prod.dist_eq,dist_self,
    max_eq_right dist_nonneg]
  exact (hs hy).2

end Flows.Anosov.Arcs
