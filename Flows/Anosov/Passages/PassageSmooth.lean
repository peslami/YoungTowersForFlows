module

public import Flows.Anosov.Passages.PassageDiskBounds

/-! # Hölder derivatives in smooth coordinates -/

@[expose] public section
open Set Filter Metric Manifold
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal Flows.Anosov.Charts
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {p : M} {η : ℝ} {b d : Chart M}

/-- Regularity at a chart point.
Use a smooth reference chart to express the derivative estimate. -/
def ChartRegular (η : ℝ) (d : Chart M) (p : M) :=
  ∃ b : Chart M, Smooth b ∧ p ∈ b.source ∧ HolderDerivative η (d ∘ b.symm) (b p)

/-- Persistence of regularity.
Keep the reference chart on a neighborhood. -/
theorem ChartRegular.near (h : ChartRegular η d p) :
    ∀ᶠ q in 𝓝 p, ChartRegular η d q := by
  obtain ⟨b,hb,hp,hf,C,hC,h⟩ := h
  have hd := b.continuousAt hp
  have ht : ContinuousAt (fun q => (b q,b q)) p := hd.prodMk hd
  filter_upwards [b.open_source.mem_nhds hp,hd.eventually (hf.eventually (by simp)),
    ht.eventually (eventually_eventually_nhds.mpr h)] with q hq hr he
  exact ⟨b,hb,hq,hr,C,hC,he⟩

/-- Regularity of the inverse.
Apply the inverse derivative bound in the same smooth coordinates. -/
theorem inverse_regular (hb : Smooth b) (hd : A.Adapted d)
    (hp : p ∈ b.source) (hq : p ∈ d.source)
    (hf : HolderDerivative η (d ∘ b.symm) (b p)) (he : 0 ≤ η) :
    HolderDerivative η (b ∘ d.symm) (d p) := by
  have hu := b.map_source hp
  have hv := d.map_source hq
  have hg := hd.2.2.1.contMDiffAt (d.open_target.mem_nhds hv)
  have ha := hb.1.contMDiffAt (b.open_source.mem_nhds hp)
  have ha' := ha.of_le (by decide : (1:WithTop ℕ∞) ≤ 3)
  have hc : ContDiffAt ℝ 1 (b ∘ d.symm) (d p) := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact (show ContMDiffAt 𝓘(ℝ, Space) 𝓘(ℝ, Coordinates) 1 b (d.symm (d p)) by
      rw [d.left_inv hq]; exact ha').comp _ hg
  apply HolderDerivative.inverse (f := d ∘ b.symm) _ hc he
  · simp only [Function.comp_apply,d.left_inv hq]
    have ht := (b.symm.continuousAt hu).tendsto
    rw [b.left_inv hp] at ht
    filter_upwards [b.open_target.mem_nhds hu,
      ht.eventually (d.open_source.eventually_mem hq)] with w hw hz
    simp only [Function.comp_apply,d.left_inv hz,b.right_inv hw,id_eq]
  · have ht := (d.symm.continuousAt hv).tendsto
    rw [d.left_inv hq] at ht
    filter_upwards [d.open_target.mem_nhds hv,
      ht.eventually (b.open_source.eventually_mem hp)] with w hw hz
    simp only [Function.comp_apply,b.left_inv hz,d.right_inv hw,id_eq]
  · simpa only [Function.comp_apply,d.left_inv hq] using hf

end Flows.Anosov.Passage
