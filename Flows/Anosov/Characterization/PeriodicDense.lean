module

public import Flows.Anosov.Sections.SectionReaches
public import Flows.Anosov.Sections.SectionStrip
public import Flows.Anosov.Geometry.BoxFinal

/-! # Density of periodic points by closing both return coordinates -/

@[expose] public section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {a d v w r ε : ℝ}

/-- For Theorem B. Positive periods. -/
def periodicPoints (A : Flow M) : Set M := {x | ∃ t : ℝ, 0 < t ∧ A.act t x = x}

/-- For Theorem B. A nonnegative visit from above the transverse disk
to below it gives a strictly positive return of the disk. -/
theorem positive_visit (ht : A.Transitive) (hb : A.Adapted b)
    (hr : 0 < r) {D : Set (ℝ × ℝ)} (hd : Icc (-r) r ×ˢ Icc (-r) r ⊆ D) :
    ∃ z ∈ D, ∃ s > 0, A.act s (disk b z) ∈ disk b '' D := by
  let U := Ioo (-r) r ×ˢ Ioo (-r) r
  have hu : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hz : (0:ℝ × ℝ) ∈ U := ⟨⟨neg_lt_zero.mpr hr,hr⟩,neg_lt_zero.mpr hr,hr⟩
  have hi : U ⊆ D := (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hd
  obtain ⟨u,v,h,hu',hv',hh,hh'⟩ := hb.1
  have hm (s : ℝ) (hs : s ∈ Ioo (-h) h) (W : Set ℝ) (hw : s ∈ W) :
      (b.source ∩ b ⁻¹' (U ×ˢ W)).Nonempty := by
    have he : ((0:ℝ × ℝ),s) ∈ b.target := by
      rw [hh']
      exact ⟨⟨⟨neg_lt_zero.mpr hu',hu'⟩,neg_lt_zero.mpr hv',hv'⟩,hs⟩
    refine ⟨_,b.map_target he,?_⟩
    rw [mem_preimage,b.right_inv he]
    exact ⟨hz,hw⟩
  have hp := hm (h/2) ⟨by linarith,by linarith⟩ (Ioi 0) (half_pos hh)
  have hq := hm (-(h/2)) ⟨by linarith,by linarith⟩ (Iio 0) (neg_lt_zero.mpr (half_pos hh))
  obtain ⟨t,ht',p,⟨hp₁,hp₂,hp₃⟩,hq₁,hq₂,hq₃⟩ := ht _ _
    (b.isOpen_inter_preimage (hu.prod isOpen_Ioi)) hp
    (b.isOpen_inter_preimage (hu.prod isOpen_Iio)) hq
  have he (x : M) (hx : x ∈ b.source) :
      A.act (b x).2 (disk b (b x).1) = x :=
    (hb.2.2.2.1 _ _ (b.map_source hx)).symm.trans (b.left_inv hx)
  change 0 < (b p).2 at hp₃
  change (b (A.act t p)).2 < 0 at hq₃
  refine ⟨(b p).1,hi hp₂,-(b (A.act t p)).2+t+(b p).2,by linarith,
    (b (A.act t p)).1,hi hq₂,?_⟩
  rw [← A.add,he p hp₁,← A.add]
  have inv (x : M) (hx : x ∈ b.source) :
      disk b (b x).1 = A.act (-(b x).2) x := by
    have hi' := congrArg (A.act (-(b x).2)) (he x hx)
    rwa [A.add,neg_add_cancel,A.zero] at hi'
  exact inv _ hq₁

/-- For Theorem B. One first visit gives a periodic point. The branch
on the unstable interval and the map on the stable interval
have fixed points independently. -/
theorem close_strip (h : A.TwoSided b (Icc a d) (Icc v w) ε)
    (had : a < d) {x y u t : ℝ} (hx : x ∈ Icc a d) (hy : y ∈ Icc v w)
    (hu : u ∈ Icc a d) (ht : t ∈ Icc v w)
    (hl : A.Link b (Icc a d) (Icc v w) x y u t) :
    ∃ z ∈ Icc a d ×ˢ Icc v w, disk b z ∈ periodicPoints A := by
  obtain ⟨B,Y,hB,hY,_,_,hb,hy',hk⟩ := h.strip had hx hy hu ht hl
  obtain ⟨z,hz,hz'⟩ := exists_mem_Icc_isFixedPt_of_mapsTo hB had.le
    (fun _ h => interior_subset (hb h))
  obtain ⟨s,hs,hs'⟩ := exists_mem_Icc_isFixedPt_of_mapsTo hY (hy.1.trans hy.2)
    (fun _ h => interior_subset (hy' h))
  have hh := hk z hz s hs
  rw [hz'.eq,hs'.eq] at hh
  obtain ⟨τ,hτ,hτ'⟩ := hh
  exact ⟨(z,s),⟨hz,hs⟩,τ,hτ.1,hτ'⟩

/-- For Theorem B. Every small rectangle supplied by the
two-sided construction near a nonperiodic center contains
a periodic point. The radius threshold precedes the choice
of the rectangle. -/
theorem periodic_near (ht : A.Transitive) (hb : A.Adapted b)
    (h₀ : (0:Coordinates) ∈ b.target) (hp : disk b 0 ∉ periodicPoints A) :
    ∃ c > 0, ∀ r : ℝ, 0 < r → r ≤ c →
      ∃ z ∈ Icc (-2*r) (2*r) ×ˢ Icc (-2*r) (2*r), disk b z ∈ periodicPoints A := by
  obtain ⟨c,hc,h⟩ := both_returns hb h₀ (fun t ht' he => hp ⟨t,ht',he⟩)
    zero_lt_one (show 2*(1:ℝ) ≤ 2 by norm_num)
  refine ⟨c,hc,?_⟩
  intro r hr hr'
  obtain ⟨l,u,d,e,hi,ho,hu,_,_,hg,hf,hg'⟩ := h r hr hr'
  let D := Icc l u ×ˢ Icc d e
  have hj : A.TwoSided b (Icc l u) (Icc d e) 1 := ⟨hu,hf,hg'⟩
  have hc' : ContinuousOn (disk b) D :=
    b.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const) hu
  have hd : IsClosed (disk b '' D) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hc').isClosed
  obtain ⟨⟨x,y⟩,hxy,hv⟩ := positive_visit ht hb hr hi
  have hp' : disk b (x,y) ∈ disk b '' D := mem_image_of_mem _ hxy
  obtain ⟨hm,hn,_⟩ := hg.afterTime hd (by norm_num) hp'
  have ht' := hn (hm.mpr hv)
  obtain ⟨⟨a,t⟩,hat,he⟩ := ht'.2.1
  have hh : -r ≤ r := by linarith
  have hlu : l < u := by
    have hl := (hi (show (-r,r) ∈ _ from ⟨left_mem_Icc.mpr hh,right_mem_Icc.mpr hh⟩)).1.1
    have hu' := (hi (show (r,r) ∈ _ from ⟨right_mem_Icc.mpr hh,right_mem_Icc.mpr hh⟩)).1.2
    linarith
  obtain ⟨z,hz,hz'⟩ := close_strip hj hlu hxy.1 hxy.2 hat.1 hat.2 ⟨_,ht',he.symm⟩
  exact ⟨z,ho hz,hz'⟩

/-- For Theorem B. The periodic points required in the basic set
hypotheses of Bowen and Ruelle are dense. Transitivity is enough
and no invariant measure is needed. -/
theorem periodic_dense (ht : A.Transitive) : Dense (periodicPoints A) := by
  refine dense_iff_inter_open.mpr fun V hV hV' => ?_
  obtain ⟨p,hp⟩ := hV'
  by_cases h : p ∈ periodicPoints A
  · exact ⟨p,hp,h⟩
  obtain ⟨_,_,_,_,_,hc⟩ := regular_boxes A
  obtain ⟨_,b,hb,hs,hz⟩ := hc p
  have h₀ : (0:Coordinates) ∈ b.target := hz ▸ b.map_source hs
  have he : disk b 0 = p := by
    change b.symm 0 = p
    rw [← hz,b.left_inv hs]
  have hi : ContinuousAt (disk b) 0 :=
    (b.symm.continuousAt h₀).comp (f := fun z : ℝ × ℝ => (z,(0:ℝ)))
      (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.mem_iff.mp
    (hi (hV.mem_nhds (show disk b 0 ∈ V by rwa [he])))
  obtain ⟨c,hc',hj⟩ := periodic_near ht hb.adapted h₀ (by rwa [he])
  let r := min c (δ/2)
  obtain ⟨z,hz',ht'⟩ := hj r (lt_min hc' (half_pos hδ)) (min_le_left _ _)
  refine ⟨disk b z,hd ?_,ht'⟩
  have hr : 2*r ≤ δ := by linarith [show r ≤ δ/2 from min_le_right _ _]
  rw [mem_closedBall,Prod.dist_eq]
  change max (dist z.1 0) (dist z.2 0) ≤ δ
  simp only [Real.dist_eq,sub_zero,max_le_iff,abs_le]
  exact ⟨⟨by linarith [hz'.1.1],hz'.1.2.trans hr⟩,by linarith [hz'.2.1],hz'.2.2.trans hr⟩

end Flows.Anosov.Flow
