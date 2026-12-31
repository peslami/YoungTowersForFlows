module

public import Flows.Anosov.Plante.PlanteSheetSet

/-! # Exclusion of compact sets locally equal to plaques -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {a : Axis} {S : Set (G.level 0)} {x y z : G.level 0}

section
open Axis

/-- Longitudinal coordinate.
Read the component along the chosen axis. -/
def Axis.along : Axis → (ℝ × ℝ) → ℝ
  | stable => Prod.snd
  | unstable => Prod.fst

/-- Continuity of the longitudinal coordinate.
Apply continuity of the coordinate projection. -/
theorem Axis.along_continuous (a : Axis) : Continuous a.along := by
  cases a
  · exact continuous_snd
  exact continuous_fst

/-- Translation in the chosen direction.
Increase the longitudinal coordinate at fixed label. -/
theorem Axis.translate (a : Axis) (u : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    a.label u = a.label (u + r • a.unit) ∧ a.along u < a.along (u + r • a.unit) := by
  cases a <;> simp [label,along,unit,hr]

end

section
open Transverse

/-- Local label preservation.
Join nearby points in a coordinate ball by an axial segment. -/
theorem Transverse.local_label (d e : G.Transverse) (a : Axis) (n : ℤ)
    (hx : x ∈ d.chart.source) (hy : G.moveInt n x ∈ e.chart.source) :
    ∀ᶠ y in 𝓝 x, a.label (d.chart x) = a.label (d.chart y) →
      a.label (e.chart (G.moveInt n x)) = a.label (e.chart (G.moveInt n y)) := by
  have hz := d.chart.map_source hx
  have h : ∀ᶠ u in 𝓝 (d.chart x), u ∈ d.domain ∧ G.moveInt n (d.point u) ∈ e.chart.source := by
    have h₁ : G.moveInt n (d.point (d.chart x)) ∈ e.chart.source := by
      rwa [show d.point (d.chart x) = _ from d.chart.left_inv hx]
    exact (d.open_domain.eventually_mem hz).and
      (((G.moveInt_continuous n).continuousAt.comp
        (d.point_continuous hz)).eventually (e.chart.open_source.eventually_mem h₁))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [d.chart.open_source.mem_nhds hx,
    (d.chart.continuousAt hx) (ball_mem_nhds _ hr)] with y hy' hr' he
  have ht := (convex_ball (d.chart x) r).mapsTo_lineMap (mem_ball_self hr) hr'
  have h₂ := d.along_constant e n a he
    (fun _ ht' => (hs (ht ht')).1) (fun _ ht' => (hs (ht ht')).2)
  rw [transition,transition,
    show d.point (d.chart x) = _ from d.chart.left_inv hx,
    show d.point (d.chart y) = _ from d.chart.left_inv hy'] at h₂
  exact h₂

/-- Increase within a plaque.
Move a short positive distance along the coordinate axis. -/
theorem Transverse.increase (d : G.Transverse) (a : Axis) (hx : x ∈ d.chart.source)
    {P : G.level 0 → Prop} (hp : ∀ᶠ y in 𝓝 x, a.label (d.chart x) = a.label (d.chart y) → P y) :
    ∃ y, P y ∧ a.along (d.chart x) < a.along (d.chart y) := by
  let f := fun r : ℝ => d.chart x + r • a.unit
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (d.chart x)) := by
    have he : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [f,zero_smul,add_zero] using he.continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have hz := d.chart.map_source hx
  have he : Tendsto (d.chart.symm ∘ f) (𝓝[>] 0) (𝓝 x) := by
    simpa only [d.chart.left_inv hx] using (d.chart.symm.continuousAt hz).tendsto.comp hf
  obtain ⟨r,hr,h₁,h₂⟩ := ((he.eventually hp).and ((hf.eventually
    (d.chart.open_target.eventually_mem hz)).and self_mem_nhdsWithin)).exists
  have h := a.translate (d.chart x) (show 0 < r from h₂)
  refine ⟨d.chart.symm (f r),hr ?_,?_⟩
  · rw [Function.comp_apply,d.chart.right_inv h₁]
    exact h.1
  rw [d.chart.right_inv h₁]
  exact h.2

end

/-- Increase after a return.
Use local label preservation for the inverse return. -/
theorem SingleAt.forward (h : SingleAt a S x) (n : ℤ) (e : G.Transverse)
    (hx : G.moveInt n x ∈ e.chart.source) :
    ∃ z ∈ S, a.along (e.chart (G.moveInt n x)) < a.along (e.chart (G.moveInt n z)) := by
  obtain ⟨d,hd,hs⟩ := h
  have ht : Tendsto (G.moveInt (-n)) (𝓝 (G.moveInt n x)) (𝓝 x) := by
    simpa only [moveInt_add,neg_add_cancel,moveInt_zero] using
      (G.moveInt_continuous (-n)).tendsto (G.moveInt n x)
  have hd' : G.moveInt (-n) (G.moveInt n x) ∈ d.chart.source := by
    rwa [moveInt_add,neg_add_cancel,moveInt_zero]
  have he := e.local_label d a (-n) hx hd'
  rw [moveInt_add,neg_add_cancel,moveInt_zero] at he
  have hp : ∀ᶠ y in 𝓝 (G.moveInt n x),
      a.label (e.chart (G.moveInt n x)) = a.label (e.chart y) → G.moveInt (-n) y ∈ S := by
    filter_upwards [he,ht.eventually hs] with y h₁ h₂ hh
    exact h₂.mpr (h₁ hh)
  obtain ⟨y,hy,hi⟩ := e.increase a hx hp
  refine ⟨_,hy,?_⟩
  rwa [moveInt_add,add_neg_cancel,moveInt_zero]

/-- Exclusion from a single chart.
A maximum of the longitudinal coordinate would admit a strict increase. -/
theorem cannot_fit (hk : IsCompact S) (hn : S.Nonempty) (ha : ∀ y ∈ S, SingleAt a S y)
    (n : ℤ) (e : G.Transverse) : ¬ MapsTo (G.moveInt n) S e.chart.source := by
  intro h
  have hc : ContinuousOn (fun y => a.along (e.chart (G.moveInt n y))) S :=
    a.along_continuous.comp_continuousOn
      (e.chart.continuousOn.comp (G.moveInt_continuous n).continuousOn h)
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn hn hc
  obtain ⟨y,hy,hl⟩ := (ha x hx).forward n e (h hx)
  exact hl.not_ge (hm hy)

/-- Exclusion of compact unions locally equal to one plaque.
Contract one compact class into a single chart. -/
theorem no_compact (hk : IsCompact S) (ha : ∀ y ∈ S, SingleAt a S y) : S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  let := isCompact_iff_compactSpace.mp (G.level_compact 0)
  obtain ⟨δ,hδ,hc⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun e : G.Transverse => e.chart.open_source)
    (fun y _ => mem_iUnion.mpr (G.transverse y))
  obtain ⟨n,hn⟩ := (uniform_class hk ha x hδ).exists
  obtain ⟨e,he⟩ := hc (G.moveInt (a.step n) x) (mem_univ _)
  exact cannot_fit (compact_class hk ha x) ⟨x,hx,Approaches.refl a x⟩
    (fun y hy => (ha y hy.1).restrict hy.2) (a.step n) e
    (fun _ hy => he (mem_ball'.mpr (hn _ hy.1 hy.2)))

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
