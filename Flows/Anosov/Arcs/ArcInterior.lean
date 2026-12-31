module

public import Flows.Anosov.Arcs.ArcMargin
public import Flows.Anosov.Visits.VisitsCompactOrigins

/-! # Interior points of the strong unstable box -/

@[expose] public section
open Flows.Framework Set Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Arcs
open Flow Transverse
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [ChartedSpace Space M]
    {A : Flow M} {P : BorelFlow M} {U : Flow.Chart M}

/-- Continuity in the three parameters.
The two label coordinates vary jointly along the family of arcs. -/
theorem place_continuous (b : Box P) (hp : P.act = A.act) :
    ContinuousOn (place b) (parameters b) := by
  have hg := b.joint.comp (continuous_fst.continuousOn (s := parameters b)) (fun _ hz => hz.1)
  unfold place
  rw [hp]
  exact A.joint.comp_continuousOn (continuous_snd.continuousOn.prodMk hg)

omit [MeasurableSpace M] in
/-- Local inverse at the transverse disk.
Translate by the time from the disk to the chosen point. After the
inverse translation, the original chart gives both labels and the
height relative to the unstable origin. -/
theorem disk_neighborhood (R : Heights A U) (hc : IsCompact (R.I ×ˢ R.J))
    {x y : ℝ} (hx : x ∈ interior R.I) (hy : y ∈ interior R.J)
    {s : ℝ} {T : Set ℝ} (hs : T ∈ 𝓝 s) :
    ∀ᶠ q in 𝓝 (A.act s (R.oU x y)), ∃ u ∈ R.I, ∃ v ∈ R.J, ∃ t ∈ T,
      A.act t (R.oU u v) = q := by
  let a := s + R.u x y
  let p := A.act s (R.oU x y)
  let f := A.act (-a)
  have hf : f p = disk U (x,y) := by
    unfold f p Heights.oU a
    rw [A.add s,A.add,neg_add_cancel,A.zero]
  have hz := R.target (x,y) ⟨interior_subset hx,interior_subset hy⟩
  have hu : f p ∈ U.source := hf.symm ▸ U.map_target hz
  have he : U (f p) = ((x,y),0) := hf ▸ U.right_inv hz
  have h₁ : ContinuousAt f p := (A.spatial (-a)).continuous.continuousAt
  have h₂ : ContinuousAt (U ∘ f) p :=
    (U.continuousOn.continuousAt (U.open_source.mem_nhds hu)).comp h₁
  have hm : R.I ×ˢ R.J ∈ 𝓝 (x,y) :=
    prod_mem_nhds (mem_interior_iff_mem_nhds.mp hx) (mem_interior_iff_mem_nhds.mp hy)
  have hw : (R.I ×ˢ R.J) ×ˢ (univ : Set ℝ) ∈ 𝓝 ((U ∘ f) p) := by
    rw [Function.comp_apply,he]
    exact prod_mem_nhds hm univ_mem
  have ht : ContinuousAt (fun q => a + R.unstableHeight (f q)) p := by
    have h₃ := ((Visits.continuous_shifts R hc).2.continuousAt hw).snd.comp h₂
    simpa only [Function.comp_def,shiftHeight,Pi.neg_apply,Function.uncurry,Heights.unstableHeight,
      sub_eq_add_neg] using h₃.const_add a
  have hs' : T ∈ 𝓝 (a + R.unstableHeight (f p)) := by
    simpa only [Heights.unstableHeight,he,zero_sub,a,add_neg_cancel_right] using hs
  filter_upwards [h₁ (U.open_source.mem_nhds hu),h₂ hw,ht hs'] with q hq hz' ht'
  refine ⟨_,hz'.1.1,_,hz'.1.2,_,ht',?_⟩
  change A.act (a + R.unstableHeight (f q)) (R.oU (U (f q)).1.1 (U (f q)).1.2) = q
  rw [← A.add,(R.recover (f q) hq).1]
  unfold f
  rw [A.add,add_neg_cancel,A.zero]

/-- Interior of an arc box in an adapted chart.
The interior labels and the height vary in an open neighborhood.
Only the points of the transverse disk need to lie in the original chart. -/
theorem open_box (b : Box P) (hp : P.act = A.act) (R : Heights A U)
    (hI : b.I = R.I) (hJ : b.J = R.J)
    (ha : ∀ x ∈ b.I, ∀ y ∈ b.J, b.arc x y = R.oU x y) :
    OpenBox b := by
  intro x hx y hy s hs
  have hc : IsCompact (R.I ×ˢ R.J) := by rw [← hI,← hJ]; exact b.compact.prod b.stableCompact
  apply mem_interior_iff_mem_nhds.mpr
  rw [show place b ((x,y),s) = A.act s (R.oU x y) by
    change P.act s (b.arc x y) = _
    rw [hp,ha _ (interior_subset hx) _ (interior_subset hy)]]
  filter_upwards [disk_neighborhood R hc (hI ▸ hx) (hJ ▸ hy) (isOpen_Ioo.mem_nhds hs)]
    with q hq
  obtain ⟨u,hu,v,hv,t,ht,he⟩ := hq
  rw [← hI] at hu
  rw [← hJ] at hv
  refine ⟨((u,v),t),⟨⟨hu,hv⟩,ht⟩,?_⟩
  change P.act t (b.arc u v) = q
  rwa [hp,ha _ hu _ hv]

end Flows.Anosov.Arcs
