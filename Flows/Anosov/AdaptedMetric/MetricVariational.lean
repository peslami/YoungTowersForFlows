module

public import Flows.Anosov.AdaptedMetric.MetricAdapted
public import Flows.Anosov.Equilibrium.Variational

/-! # Variational data for the adapted metric -/

@[expose] public section
open MeasureTheory Flows.Framework
noncomputable section
namespace Flows.Anosov.Flow.AdaptedMetric

/-- Transfer of Hölder bounds.
Use one distance comparison constant, independent of the observable. -/
theorem change_bound {X E : Type*} (d e : MetricSpace X) [NormedAddCommGroup E]
    {C : ℝ} (hc : 1 ≤ C) (h : ∀ x y, @dist X d.toDist x y ≤ C * @dist X e.toDist x y)
    {f : X → E} {α K : ℝ} (ha : 0 < α) (hf : @HolderControl X E d _ f α K) :
    @HolderControl X E e _ f α (K * C ^ α) := by
  obtain ⟨hk,hb,hv⟩ := hf
  have hC := zero_le_one.trans hc
  refine ⟨by positivity,fun x => (hb x).trans
    (le_mul_of_one_le_right hk (Real.one_le_rpow hc ha.le)),fun x y => ?_⟩
  have h₁ : 0 ≤ @dist X d.toDist x y := by let := d; exact dist_nonneg
  have h₂ : 0 ≤ @dist X e.toDist x y := by let := e; exact dist_nonneg
  rw [mul_assoc,← Real.mul_rpow hC h₂]
  exact (hv x y).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h₁ (h x y) ha.le) hk)

variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    {A : Flow M} (G : A.AdaptedMetric)

/-- Pressure is unchanged.
The measurable action and all invariant measures are identical. -/
theorem pressure_eq (φ : M → ℝ) :
    @Flow.pressure M G.space _ _ G.model φ = A.pressure φ := rfl

/-- The same equilibrium measures.
Transfer the exponent of the potential in both directions. -/
theorem equilibrium_iff (φ : M → ℝ) (μ : Measure M) :
    @Flow.Equilibrium M G.space _ _ G.model φ μ ↔ A.Equilibrium φ μ := by
  obtain ⟨C,hC,h⟩ := G.comparable_dist
  constructor
  · rintro ⟨⟨α,K,ha,ha',hf⟩,hr⟩
    exact ⟨⟨α,_,ha,ha',change_bound G.space _ hC (fun x y => (h x y).1) ha hf⟩,hr⟩
  · rintro ⟨⟨α,K,ha,ha',hf⟩,hr⟩
    exact ⟨⟨α,_,ha,ha',change_bound _ G.space hC (fun x y => (h x y).2) ha hf⟩,hr⟩

/-- Return to the original distance.
For each pair of exponents the exponential rate is preserved.
The constant acquires the corresponding powers of the distance comparison. -/
theorem mixing [BorelSpace M] {μ : Measure M} {𝕜 : Type*} [RCLike 𝕜]
    (hm : @Flow.ExponentialMixing M G.space _ _ G.model _ μ 𝕜 _) :
    A.ExponentialMixing μ 𝕜 := by
  obtain ⟨D,hD,h⟩ := G.comparable_dist
  intro α β ha ha' hb hb'
  obtain ⟨C,c,hC,hc,k⟩ := hm α β ha ha' hb hb'
  have hd := zero_lt_one.trans_le hD
  refine ⟨C * D ^ α * D ^ β,c,by positivity,hc,?_⟩
  intro f g K L hf hg t ht
  have he := k f g _ _ (change_bound _ G.space hD (fun x y => (h x y).2) ha hf)
    (change_bound _ G.space hD (fun x y => (h x y).2) hb hg) t ht
  exact he.trans_eq (by ring)

end Flows.Anosov.Flow.AdaptedMetric
