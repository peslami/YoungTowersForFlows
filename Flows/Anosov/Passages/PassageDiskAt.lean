module

public import Flows.Anosov.Passages.PassageSecondDisk
public import Flows.Anosov.Passages.PassageRegularAtlas
public import Flows.Anosov.Geometry.BoxProjection

/-! # Retention of the smooth disk -/

@[expose] public section
noncomputable section
open Manifold Set Filter
open scoped Topology
namespace Flows.Anosov
open Charts

/-- Persistence of the first derivative estimate.
Restrict the estimate to a smaller neighborhood. -/
theorem Charts.HolderDerivative.near
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {η : ℝ} {x : E} (h : HolderDerivative η f x) :
    ∀ᶠ y in 𝓝 x, HolderDerivative η f y := by
  obtain ⟨hf,C,hC,h⟩ := h
  have ht : ContinuousAt (fun y : E => (y,y)) x := continuousAt_id.prodMk continuousAt_id
  filter_upwards [hf.eventually (by simp),ht.eventually (eventually_eventually_nhds.mpr h)]
    with y hy hh
  exact ⟨hy,C,hC,hh⟩

/-- Persistence of the second derivative estimate.
Restrict the second derivative data near the point. -/
theorem Charts.HolderSecond.near
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {η : ℝ} {x : E} (h : HolderSecond η f x) :
    ∀ᶠ y in 𝓝 x, HolderSecond η f y :=
  (h.1.eventually (by simp)).and h.2.near

section
open Passage
open Flow Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b d : Chart M} {p : M} {η h : ℝ} {J : Coordinates → Coordinates}

/-- Local disk coordinates.
Retain both the original disk and the inverse time coordinate. -/
def Passage.DiskAt (A : Flow M) (η : ℝ) (d : Chart M) (p : M) :=
  ∃ (b : Chart M) (h : ℝ) (J : Coordinates → Coordinates), Smooth b ∧
    (∀ᶠ q in 𝓝 p, Aligned A b A.stable A.unstable q) ∧
    HolderDerivative η (d ∘ b.symm) (b p) ∧ HolderSecond η J (b p) ∧
    ∀ᶠ q in 𝓝 p, (d q).2 = (J (b q)).2 ∧ ((d q).2 = 0 → (b q).2 = h)

/-- First derivative regularity.
Read the estimate from the disk coordinates. -/
theorem Passage.DiskAt.regular (hd : DiskAt A η d p) : ChartRegular η d p := by
  obtain ⟨b,_,_,hb,ha,hh,_⟩ := hd
  exact ⟨b,hb,ha.self_of_nhds.1,hh⟩

/-- Persistence of disk coordinates.
Restrict the same local description to nearby points. -/
theorem Passage.DiskAt.near (hd : DiskAt A η d p) : ∀ᶠ q in 𝓝 p, DiskAt A η d q := by
  obtain ⟨b,h,J,hb,ha,hh,hJ,hz⟩ := hd
  have hc := b.continuousAt ha.self_of_nhds.1
  filter_upwards [eventually_eventually_nhds.mpr ha,hc.eventually hh.near,hc.eventually hJ.near,
    eventually_eventually_nhds.mpr hz] with q h₁ h₂ h₃ h₄
  exact ⟨b,h,J,hb,h₁,h₂,h₃,h₄⟩

/-- Zero inverse time.
Identify the zero-time points with the original horizontal disk. -/
theorem Passage.zero_time (hp : p ∈ b.source)
    (hJ : HolderDerivative η J (b p)) (hz : J (b p) = ((b p).1,0))
    (hR : diskFlow A b (b p).2 ∘ J =ᶠ[𝓝 (b p)] id) :
    ∀ᶠ q in 𝓝 p, (J (b q)).2 = 0 → (b q).2 = (b p).2 :=
  Flows.Anosov.Flow.zero_time hp hJ hz hR

end
end Flows.Anosov
