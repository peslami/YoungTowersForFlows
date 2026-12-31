module

public import Flows.Anosov.Geometry.BoxFlowBox

/-! # Regularity of the chart and inverse on a common flow box -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow
open Flows.Anosov.Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b d : Chart M} {p : M} {η : ℝ}

/-- Inverse coordinate regularity.
Identify the inverse maps near the center and transfer the Hölder estimate. -/
theorem inverse_regular (hb : Normal.Smooth b) (hd : A.Adapted d)
    (hp : p ∈ b.source) (hq : p ∈ d.source) (hz : d p = 0)
    (hf : HolderDerivative η (d ∘ b.symm) (b p)) (he : 0 ≤ η) :
    HolderDerivative η (b ∘ d.symm) 0 := by
  have hy : (0:Coordinates) ∈ d.target := hz ▸ d.map_source hq
  have h₀ : d.symm 0 = p := by rw [← hz,d.left_inv hq]
  have hc : Tendsto d.symm (𝓝 0) (𝓝 p) := h₀ ▸ (d.symm.continuousAt hy).tendsto
  have h₁ : (b ∘ d.symm) 0 = b p := congrArg b h₀
  have hh := hd.2.2.1.contMDiffAt (d.open_target.mem_nhds hy)
  have hg : ContDiffAt ℝ 1 (b ∘ d.symm) 0 := by
    have hb' : ContMDiffAt I₃ Iᶜ 1 b (d.symm 0) := by
      rw [h₀]
      exact (hb.1.contMDiffAt (b.open_source.mem_nhds hp)).of_le (by decide)
    exact (hb'.comp 0 hh).contDiffAt
  refine HolderDerivative.inverse (f := d ∘ b.symm) (by rw [h₁]; exact hf) hg he ?_ ?_
  · rw [h₁]
    have ht : Tendsto b.symm (𝓝 (b p)) (𝓝 p) :=
      by simpa only [b.left_inv hp] using (b.symm.continuousAt (b.map_source hp)).tendsto
    filter_upwards [ht (d.open_source.mem_nhds hq),b.open_target.mem_nhds (b.map_source hp)]
      with x hx hx'
    exact (congrArg b (d.left_inv hx)).trans (b.right_inv hx')
  filter_upwards [hc (b.open_source.mem_nhds hp),d.open_target.mem_nhds hy] with y hy hy'
  exact (congrArg d (b.left_inv hy)).trans (d.right_inv hy')

/-- Uniform coordinate regularity.
Use a single bound on the difference of derivatives for all pairs in the set. -/
def RegularOn {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (η : ℝ) (f : E → F) (U : Set E) :=
  (∀ x ∈ U, ContDiffAt ℝ 1 f x) ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ C * ‖x-y‖^η

/-- Common neighborhood for two variables.
Intersect the two neighborhoods obtained from the product topology. -/
theorem pair_nhds {E : Type} [TopologicalSpace E] {x : E} {P : E → E → Prop}
    (h : ∀ᶠ y in 𝓝 (x,x), P y.1 y.2) : ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, P y z := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp h
  exact ⟨U ∩ V,inter_mem hU hV,fun y hy z hz =>
    h (show (y,z) ∈ U ×ˢ V from ⟨hy.1,hz.2⟩)⟩

/-- Uniform regularity near a point.
Shrink the neighborhood so the derivative estimate holds on every subset. -/
theorem uniform_near {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : HolderDerivative η f x) :
    ∃ U ∈ 𝓝 x, ∀ V ⊆ U, RegularOn η f V := by
  obtain ⟨C,hC,h⟩ := hf.2
  obtain ⟨U,hU,h⟩ := pair_nhds (P := fun y z =>
    ‖fderiv ℝ f y-fderiv ℝ f z‖ ≤ C * ‖y-z‖^η) h
  have h₁ : {y | ContDiffAt ℝ 1 f y} ∈ 𝓝 x := hf.1.eventually (by simp)
  exact ⟨_,inter_mem hU h₁,fun _ hW =>
    ⟨fun _ hx => (hW hx).2,C,hC,fun y hy z hz => h y (hW hy).1 z (hW hz).1⟩⟩

/-- Regular flow box.
Control both coordinate maps and the parametrization of the disk on their full domains. -/
structure RegularBox (A : Flow M) (η : ℝ) (b d : Chart M) : Prop where
  smooth : Normal.Smooth b
  adapted : A.Adapted d
  source : d.source ⊆ b.source
  labels : RegularOn η (d ∘ b.symm) (b '' d.source)
  inverse : RegularOn η (b ∘ d.symm) d.target
  surface : RegularOn η (b ∘ disk d) {u | (u,0) ∈ d.target}

omit [ChartedSpace Space M] in
/-- Regularity on the disk.
Compose the inverse coordinate map with the zero height inclusion. -/
theorem disk_regular (hr : HolderDerivative η (b ∘ d.symm) 0)
    (he : 0 < η) (he' : η ≤ 1) :
    HolderDerivative η (b ∘ disk d) 0 := by
  have h : ContDiffAt ℝ 2 (fun u : ℝ × ℝ => (u,(0:ℝ))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  exact hr.comp (f := fun u : ℝ × ℝ => (u,(0:ℝ)))
    (HolderDerivative.of_two he.le he' h) he.le

/-- Restriction to a common box.
Intersect the three neighborhoods for the derivative estimates before choosing a cube. -/
theorem regular_restrict (hb : Normal.Smooth b) (hd : A.Adapted d)
    (hp : p ∈ b.source) (hq : p ∈ d.source) (hz : d p = 0)
    (hf : HolderDerivative η (d ∘ b.symm) (b p)) (he : 0 < η) (he' : η ≤ 1) :
    ∃ e : Chart M, RegularBox A η b e ∧ p ∈ e.source ∧ e p = 0 := by
  have hi := inverse_regular hb hd hp hq hz hf he.le
  obtain ⟨U,hU,hf'⟩ := uniform_near hf
  obtain ⟨V,hV,hi'⟩ := uniform_near hi
  obtain ⟨W,hW,hs⟩ := uniform_near (disk_regular (b := b) (d := d)
    hi he he')
  have hy : (0:Coordinates) ∈ d.target := hz ▸ d.map_source hq
  have h₀ : d.symm 0 = p := by rw [← hz,d.left_inv hq]
  have hc : Tendsto d.symm (𝓝 0) (𝓝 p) := h₀ ▸ (d.symm.continuousAt hy).tendsto
  have h₁ : ∀ᶠ z in 𝓝 (0:Coordinates),
      z ∈ d.target ∧ d.symm z ∈ b.source ∧ b (d.symm z) ∈ U ∧ z ∈ V ∧ z.1 ∈ W := by
    filter_upwards [d.open_target.mem_nhds hy,hc (b.open_source.mem_nhds hp),
      hc ((b.continuousAt hp) hU),hV,continuousAt_fst hW] with z h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁,h₂,h₃,h₄,h₅⟩
  obtain ⟨r,hr,h⟩ := Labels.cube_nhds h₁
  let e := (d.symm.restrOpen (Labels.cube r) (Labels.cube_open r)).symm
  have ht : e.target = Labels.cube r :=
    inter_eq_right.mpr (show Labels.cube r ⊆ d.target from fun z hz => (h z hz).1)
  have ht' : e.target ⊆ d.target := fun z hz => (h z (ht ▸ hz)).1
  have h₂ (q : M) (hq : q ∈ e.source) : q ∈ b.source ∧ b q ∈ U := by
    have hy := h (e q) (ht ▸ e.map_source hq)
    have hi : d.symm (e q) = q := e.left_inv hq
    rw [hi] at hy
    exact ⟨hy.2.1,hy.2.2.1⟩
  have h₃ : e.source ⊆ d.source := fun _ h => h.1
  have h₄ : A.Adapted e :=
    ⟨⟨r,r,r,hr,hr,hr,ht⟩,hd.2.1.mono h₃,hd.2.2.1.mono ht',
      fun u t h => hd.2.2.2.1 u t (ht' h),fun q h => hd.2.2.2.2 q (h₃ h)⟩
  refine ⟨e,⟨hb,h₄,fun q h => (h₂ q h).1,hf' _ ?_,hi' _ ?_,hs _ ?_⟩,?_,hz⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact (h₂ q hq).2
  · exact fun z hz => (h z (ht ▸ hz)).2.2.2.1
  · exact fun u hu => (h (u,0) (ht ▸ hu)).2.2.2.2
  · exact ⟨hq,show d p ∈ Labels.cube r from hz.symm ▸ Labels.cube_mem hr⟩

/-- Regular flow boxes.
Both projected line fields and the two labels have a common exponent at all points. -/
theorem regular_boxes (A : Flow M) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ Normal.RegularLine A A.unstable A.stable η ∧
      Normal.RegularLine A A.stable A.unstable η ∧
      ∀ p, ∃ b d : Chart M, RegularBox A η b d ∧ p ∈ d.source ∧ d p = 0 := by
  obtain ⟨η,he,he',hu,hs⟩ := Normal.regular_lines A
  refine ⟨η,he,he',hu,hs,fun p => ?_⟩
  obtain ⟨b,F,hb,hp,hf,hz,ha,ht⟩ := Normal.coordinates p hu hs he he'.le
  obtain ⟨d,hd,hq,hz,heq⟩ := Labels.box_exact (f := F ∘ b) hz ha ht
  have hc : Tendsto b.symm (𝓝 (b p)) (𝓝 p) := by
    simpa only [b.left_inv hp] using (b.symm.continuousAt (b.map_source hp)).tendsto
  have hh : d ∘ b.symm =ᶠ[𝓝 (b p)] F := by
    filter_upwards [hc.eventually heq,b.open_target.mem_nhds (b.map_source hp)] with x hx hx'
    exact hx.trans (congrArg F (b.right_inv hx'))
  exact ⟨b,regular_restrict hb hd hp hq hz (hf.congr hh) he he'.le⟩

end Flows.Anosov.Flow
