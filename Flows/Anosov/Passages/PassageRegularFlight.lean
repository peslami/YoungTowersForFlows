module

public import Flows.Anosov.Passages.PassageRegularAtlas

/-! # Hölder regularity of the flight derivative -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal Flows.Anosov.Charts
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {p : M} {η T : ℝ} {d e : Chart M}

/-- Regularity at fixed time.
Compose the inverse chart and time map with the terminal chart. -/
theorem regular_flight (hd : A.Adapted d) (hp : p ∈ d.source)
    (hu : ChartRegular η d p) (hv : ChartRegular η e (A.act T p))
    (he : 0 ≤ η) (he' : η ≤ 1) :
    HolderDerivative η (flight A d e T) (d p) := by
  obtain ⟨b,hb,hp',hf⟩ := hu
  obtain ⟨c,hc,hq',hg⟩ := hv
  have hm : A.act (-(-T)) (b.symm (b p)) ∈ c.source := by
    rwa [neg_neg,b.left_inv hp']
  have h₁ := inverse_regular hb hd hp' hp hf he
  have h₂ := HolderDerivative.of_two he he' (backward_regular A hc hb (b.map_source hp') hm)
  have h₃ : HolderDerivative η (e ∘ c.symm) (backward A c b (-T) (b p)) := by
    rwa [backward,neg_neg,b.left_inv hp']
  have h₄ : HolderDerivative η ((e ∘ c.symm) ∘ backward A c b (-T)) ((b ∘ d.symm) (d p)) := by
    rw [Function.comp_apply,d.left_inv hp]
    exact h₃.comp h₂ he
  apply (h₄.comp h₁ he).congr
  have ht := (d.symm.continuousAt (d.map_source hp)).tendsto
  rw [d.left_inv hp] at ht
  have hs := (A.spatial T).continuous.continuousAt.tendsto.comp ht
  filter_upwards [ht.eventually (b.open_source.eventually_mem hp'),
    hs.eventually (c.open_source.eventually_mem hq')] with w hw hz
  change A.act T (d.symm w) ∈ c.source at hz
  simp only [flight,Function.comp_apply,backward,neg_neg,b.left_inv hw,c.left_inv hz]

end Flows.Anosov.Passage
