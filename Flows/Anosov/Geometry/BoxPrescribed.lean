module

public import Flows.Anosov.Geometry.BoxOnSlice

/-! # Adapted charts with prescribed transverse disk -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow
open Flows.Anosov.Charts
open Flows.Anosov.Flow.Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {p : M} {η : ℝ}

/-- Zero return coordinate.
The right inverse identity places the point on the specified slice. -/
theorem zero_time {J : Coordinates → Coordinates} (hp : p ∈ b.source)
    (hJ : HolderDerivative η J (b p)) (hz : J (b p) = ((b p).1,0))
    (hR : diskFlow A b (b p).2 ∘ J =ᶠ[𝓝 (b p)] id) :
    ∀ᶠ q in 𝓝 p, (J (b q)).2 = 0 → (b q).2 = (b p).2 := by
  have hc := b.continuousAt hp
  have hd : ContinuousAt (fun q => ((J (b q)).1,(b p).2)) p :=
    (hJ.1.continuousAt.comp hc).fst.prodMk continuousAt_const
  have hm : ((J (b p)).1,(b p).2) ∈ b.target := by rw [hz]; exact b.map_source hp
  filter_upwards [hd.eventually (b.open_target.mem_nhds hm),hc.eventually hR] with q hq hq'
  intro he
  change b (A.act (J (b q)).2 (b.symm ((J (b q)).1,(b p).2))) = b q at hq'
  rw [he,A.zero,b.right_inv hq] at hq'
  simpa using congrArg Prod.snd hq'.symm

/-- Characterization of the slice.
The left inverse identity gives the converse on a smaller neighborhood. -/
theorem slice_zero {J : Coordinates → Coordinates} (hp : p ∈ b.source)
    (hJ : HolderDerivative η J (b p)) (hz : J (b p) = ((b p).1,0))
    (hl : J ∘ diskFlow A b (b p).2 =ᶠ[𝓝 ((b p).1,0)] id)
    (hr : diskFlow A b (b p).2 ∘ J =ᶠ[𝓝 (b p)] id) :
    ∀ᶠ q in 𝓝 p, (J (b q)).2 = 0 ↔ (b q).2 = (b p).2 := by
  have hc : ContinuousAt (fun q => ((b q).1,(0:ℝ))) p :=
    (b.continuousAt hp).fst.prodMk continuousAt_const
  filter_upwards [zero_time hp hJ hz hr, b.open_source.mem_nhds hp,
    hc.eventually hl] with q hq hu hv
  refine ⟨hq,fun h => ?_⟩
  change J (b (A.act 0 (b.symm ((b q).1,(b p).2)))) = ((b q).1,0) at hv
  rw [← h,A.zero,Prod.mk.eta,b.left_inv hu] at hv
  exact congrArg Prod.snd hv

/-- Box adapted to the slice.
Extend the first label from the prescribed disk, taking its time coordinate
for the box and pairing it with the second first integral. -/
theorem slice_box (hu : RegularLine A A.unstable A.stable η)
    (hs : RegularLine A A.stable A.unstable η) (he : 0 < η) (he' : η ≤ 1)
    (hb : Smooth b) (hp : p ∈ b.source) (hx : (coords b p (A.X p)).2 ≠ 0) :
    ∃ d : Chart M, A.Adapted d ∧ p ∈ d.source ∧ d p = 0 ∧
      HolderDerivative η (d ∘ b.symm) (b p) ∧
      HolderDerivative η (b ∘ d.symm) 0 ∧ HolderDerivative η (b ∘ disk d) 0 ∧
      ∀ᶠ q in 𝓝 p, (d q).2 = 0 ↔ (b q).2 = (b p).2 := by
  obtain ⟨_,_,h⟩ := disk_label p A.stable_line A.unstable_line hs he he'
  obtain ⟨c,_,h'⟩ := disk_label p A.unstable_line A.stable_line hu he he'
  obtain ⟨_,hg⟩ := h.extend (fun t q v => (A.invariant t q v).1.mpr) he he'
  obtain ⟨H,hh⟩ := h'.extend (fun t q v => (A.invariant t q v).2.mpr) he he'
  obtain ⟨G,J,hG,hJ,hz,hl,hr,ht⟩ := ((hg.change hb hp he he').on_slice hx he he').extend_time
    (fun t q v => (A.invariant t q v).1.mpr) he he'
  have hH := hh.change hb hp he he'
  obtain ⟨hf,h₀,ha,htr⟩ := together hG hH he he'
  obtain ⟨d,hd,hp',hz',heq⟩ := Labels.box_exact
    (f := pair G (H ∘ Normal.backward A c b 0) ∘ b) h₀ ha htr
  have hc : Tendsto b.symm (𝓝 (b p)) (𝓝 p) := by
    simpa only [b.left_inv hp] using (b.symm.continuousAt (b.map_source hp)).tendsto
  have hf' : HolderDerivative η (d ∘ b.symm) (b p) := by
    apply hf.congr
    filter_upwards [hc.eventually heq,b.open_target.mem_nhds (b.map_source hp)] with x hx hx'
    simpa only [Function.comp_apply,b.right_inv hx'] using hx
  have hi := inverse_regular hb hd hp hp' hz' hf' he.le
  refine ⟨d,hd,hp',hz',hf',hi,disk_regular (b := b) (d := d) hi he he',?_⟩
  filter_upwards [heq,slice_zero hp hJ hz hl hr] with q hq hq'
  rw [hq]
  change (G (b q)).2 = 0 ↔ _
  rw [ht]
  exact hq'

/-- For Lemma 11.1. Regularity on prescribed transverse disks.
The two projected lines, labels, inverse coordinates and disk parametrization
have a single Hölder exponent for their derivatives. -/
theorem prescribed_disks (A : Flow M) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ (b : Chart M) (x : Coordinates),
      Smooth b → x ∈ b.target → (velocity A b x).2 ≠ 0 →
      Projected A b A.unstable η x ∧ Projected A b A.stable η x ∧
      ∃ d : Chart M, A.Adapted d ∧ b.symm x ∈ d.source ∧ d (b.symm x) = 0 ∧
        HolderDerivative η (d ∘ b.symm) x ∧
        HolderDerivative η (b ∘ d.symm) 0 ∧ HolderDerivative η (b ∘ disk d) 0 ∧
        ∀ᶠ q in 𝓝 (b.symm x), (d q).2 = 0 ↔ (b q).2 = x.2 := by
  obtain ⟨η,he,he',hu,hs⟩ := regular_lines A
  refine ⟨η,he,he',fun b x hb hx hX =>
    ⟨hu.projected A.unstable_line A.stable_line he he'.le hb hx hX,
     hs.projected A.stable_line A.unstable_line he he'.le hb hx hX,?_⟩⟩
  simpa only [b.right_inv hx] using slice_box hu hs he he'.le hb (b.map_target hx) hX

end Flows.Anosov.Flow
