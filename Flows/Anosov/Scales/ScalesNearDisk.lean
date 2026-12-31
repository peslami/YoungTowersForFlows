module

public import Flows.Anosov.Scales.ScalesArrival
public import Flows.Anosov.Scales.ScalesProjection

/-! # Projections near a prescribed flight -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U W : Box A} {T r x y : ℝ} {p : ℝ × ℝ}
variable {ε H : ℝ}

/-- Chart continuity.
Choose a uniform neighborhood of a compact subset. -/
theorem chart_near {X Y : Type} [MetricSpace X] [MetricSpace Y] {f : X → Y}
    {K D : Set X} (hk : IsCompact K) (hd : IsOpen D) (hi : K ⊆ D)
    (hf : ContinuousOn f D) (he : 0 < ε) :
    ∃ d > 0, ∀ x ∈ K, ∀ y, dist y x < d → y ∈ D ∧ dist (f y) (f x) < ε := by
  let E := {z : X × X | z.1 ∈ D ∧ dist (f z.1) (f z.2) < ε}
  let g : X → X × X := fun x => (x,x)
  have h₁ : g '' K ⊆ interior E := by
    rintro _ ⟨x,hx,rfl⟩
    have hc := hf.continuousAt (hd.mem_nhds (hi hx))
    have ht : ContinuousAt (fun z : X × X => dist (f z.1) (f z.2)) (x,x) :=
      (hc.comp continuousAt_fst).dist (hc.comp continuousAt_snd)
    exact mem_interior_iff_mem_nhds.mpr (inter_mem
      ((hd.preimage continuous_fst).mem_nhds (hi hx))
      (ht (gt_mem_nhds (show dist (f x) (f x) < ε by simpa))))
  obtain ⟨d,hd',h⟩ := (hk.image (continuous_id.prodMk continuous_id)).exists_thickening_subset_open
    isOpen_interior h₁
  refine ⟨d,hd',fun x hx y hy => interior_subset (h (show (y,x) ∈ _ from ?_))⟩
  exact mem_thickening_iff.mpr ⟨g x,mem_image_of_mem g hx,by simpa [g,Prod.dist_eq,hd']⟩

/-- Nearby flights.
Vary the initial point in a bounded time range. -/
theorem near_flight (U : Box A) (H : ℝ) (he : 0 < ε) :
    ∃ r > 0, ∀ T : ℝ, |T| ≤ H → ∀ p ∈ closedBall (0 : ℝ × ℝ) (2*U.r),
      ∀ z ∈ ball ((p,(0:ℝ)) : Coordinates) r, z ∈ U.b.target ∧
        dist (A.act T (U.b.symm z)) (A.act T (disk U.b p)) < ε := by
  let F : ℝ × Coordinates → M := fun z => A.act z.1 (U.b.symm z.2)
  have hc : ContinuousOn F (univ ×ˢ U.b.target) := by
    intro z hz
    have hh := (U.b.symm.continuousAt hz.2).comp (x := z) continuousAt_snd
    exact (A.joint.continuousAt.comp (continuousAt_fst.prodMk hh)).continuousWithinAt
  obtain ⟨r,hr,h⟩ := chart_near
    ((isCompact_Icc (a := -H) (b := H)).prod
      (isCompact_closedBall (0 : Coordinates) (2*U.r))) (isOpen_univ.prod U.b.open_target)
    (prod_mono (subset_univ _) U.outer) hc he
  refine ⟨r,hr,?_⟩
  intro T hT p hp z hz
  have ht : (p,(0:ℝ)) ∈ closedBall (0:Coordinates) (2*U.r) := by
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le hp (by simp [U.pos.le])
  have hh := h (T,(p,0)) ⟨abs_le.mp hT,ht⟩ (T,z)
    (by rw [Prod.dist_eq,dist_self]; exact max_lt hr hz)
  exact ⟨hh.1.2,hh.2⟩

/-- Projection to one disk.
Retain the local projection and control its coordinates. -/
theorem near_disk (U W : Box A) (H : ℝ) (he : 0 < ε) :
    ∃ r > 0, ∀ T : ℝ, |T| ≤ H → ∀ p ∈ closedBall (0 : ℝ × ℝ) (2*U.r),
      ∀ q ∈ closedBall (0 : ℝ × ℝ) (2*W.r), dist (A.act T (disk U.b p)) (disk W.b q) < r →
        Projects U W T p r ∧
        ∀ z ∈ ball ((p,(0:ℝ)) : Coordinates) r, dist (flight A U.b W.b T z) (q,0) < ε := by
  obtain ⟨d,hd,h⟩ := chart_near W.compact_outer W.b.open_source
    (fun _ hz => hz.1) W.b.continuousOn he
  obtain ⟨r,hr,hr'⟩ := near_flight U H (half_pos hd)
  refine ⟨min r (d/2),lt_min hr (half_pos hd),?_⟩
  intro T hT p hp q hq hq'
  have ht : (q,(0:ℝ)) ∈ closedBall (0:Coordinates) (2*W.r) := by
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le hq (by simp [W.pos.le])
  have hw : W.b (disk W.b q) = (q,0) := W.b.right_inv (W.outer ht)
  have hm : disk W.b q ∈ W.outerBox :=
    ⟨W.b.map_target (W.outer ht),show W.b (disk W.b q) ∈ _ from hw.symm ▸ ht⟩
  have hh (z) (hz : z ∈ ball (p,(0:ℝ)) (min r (d/2))) :
      z ∈ domain A U.b W.b T ∧ dist (flight A U.b W.b T z) (q,0) < ε := by
    obtain ⟨ha,hb⟩ := hr' T hT p hp z (ball_subset_ball (min_le_left _ _) hz)
    have hk := h _ hm (A.act T (U.b.symm z)) (lt_of_le_of_lt
      (dist_triangle _ (A.act T (disk U.b p)) _)
      ((add_lt_add hb (lt_min_iff.mp hq').2).trans_eq (add_halves d)))
    rw [hw] at hk
    exact ⟨⟨ha,hk.1⟩,hk.2⟩
  exact ⟨fun z hz => (hh z hz).1,fun z hz => (hh z hz).2⟩

/-- Finite atlas.
Use simultaneous radii for all pairs of disks. -/
theorem near_atlas (P : Parameters A) (H : ℝ) (he : 0 < ε) :
    ∃ r > 0, ∀ U ∈ P.s, ∀ W ∈ P.s, ∀ T : ℝ, |T| ≤ H →
      ∀ p ∈ closedBall (0 : ℝ × ℝ) (2*U.r),
      ∀ q ∈ closedBall (0 : ℝ × ℝ) (2*W.r), dist (A.act T (disk U.b p)) (disk W.b q) < r →
        Projects U W T p r ∧
        ∀ z ∈ ball ((p,(0:ℝ)) : Coordinates) r, dist (flight A U.b W.b T z) (q,0) < ε := by
  classical
  choose r hr h using fun U W : Box A => near_disk U W H he
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image (P.s ×ˢ P.s)
    (fun v => r v.1 v.2) (P.nonempty.product P.nonempty)
  refine ⟨r a.1 a.2,hr _ _,?_⟩
  intro U hu W hw T hT p hp q hq hh
  have he' := ha (U,W) (Finset.mem_product.mpr ⟨hu,hw⟩)
  obtain ⟨h₁,h₂⟩ := h U W T hT p hp q hq (hh.trans_le he')
  exact ⟨(ball_subset_ball he').trans h₁,fun z hz => h₂ z (ball_subset_ball he' hz)⟩

end Flows.Anosov.Scales
