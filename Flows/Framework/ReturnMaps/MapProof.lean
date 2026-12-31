module

public import Flows.Framework.ReturnMaps.MapProofSection

/-! # The map construction on the retained futures -/

@[expose] public section
open MeasureTheory Set Function Filter Topology
namespace Flows.Framework.PlaqueJacobian
open Tower Past
variable {X Y ι S M : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MetricSpace X]
    [MeasurableSpace S] [MetricSpace S] [MeasurableSpace M] [MetricSpace M]
    [BorelSpace M] [TopologicalSpace.SeparableSpace M] [MeasurableSpace ι] [Countable ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSingletonClass ι]
    [MetricSpace Y] [MeasurableSpace Y] [CompactSpace Y] [BorelSpace Y]
    {ψ : BorelFlow M} {P : SectionMap ψ S}
    {B : BranchData X Y ι} {F : X → X} {A : ι → Set X}
    {μ : Measure X} {ν : ι → Measure X} {J : ι → X → Y → ℝ} {H : Y → Y → X → ℝ}
    {K β C α c L γ : ℝ} {y : Y} {p : X × Y → S} {prev : S → S} {l : ι → ℕ}

/-- Proposition 2.9 (From maps to flows). The geometric input consists
of the plaque change of variables, the stable and unstable Jacobian
estimates, contraction in the two plaque coordinates and the two roof
bounds along section orbits. The return length r is measured before
restriction to infinite futures. The additional time estimates enter
only in the implication for the grouped structure. -/
theorem maps
    (g : PlaqueJacobian B F A μ ν (fun i x => J i x y) (fun i => H (B.stable i y) y))
    (d : Cocycle F A B.stable J H K β) (hu : futures.UniqueStrip F A)
    (hp : Measurable p) (hv : Measurable prev) (hinv : LeftInverse prev P.f)
    (hl : ∀ i, 0 < l i) (he : ∀ i, Continuous (B.stable i))
    (hit : ∀ i x, x ∈ A i → ∀ v, P.f^[l i] (p (x,v)) = p (F x,B.stable i v))
    (x₀ : X) (hc : Continuous fun v => p (x₀,v)) (hi : Injective fun v => p (x₀,v))
    {δ ε : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (hs : ∀ z v w n, dist (P.f^[n] (p (z,v))) (P.f^[n] (p (z,w))) ≤ δ n)
    (hε : Tendsto ε atTop (𝓝 0))
    (hsep : ∀ x z : futures F A, ∀ N, 0 < N →
      (∀ j < N, ∃ i, F^[j] x.val ∈ A i ∧ F^[j] z.val ∈ A i) →
      dist x.val z.val ≤ ε (countSteps l x N))
    (ha : α < 1)
    (hst : ∀ (x : futures F A) v w j,
      |roofDiff P.f P.τ (p (x.val,v)) (p (x.val,w)) j| ≤ C * α ^ j)
    (hun : ∀ (x z : futures F A) v N, 0 < N →
      (∀ j < N, ∃ i, F^[j] x.val ∈ A i ∧ F^[j] z.val ∈ A i) →
      ∀ j < countSteps l x N, |roofDiff P.f P.τ (p (x.val,v)) (p (z.val,v)) j| ≤
        C * α ^ (countSteps l x N - j))
    (hpos : 0 < c) (hlow : ∀ z, c ≤ P.τ z) (hL : 0 < L) (ht : ∀ z, |P.τ z| ≤ L)
    {r : X → ℕ} (hr : Integrable (fun z => (r z : ℝ)) μ)
    (hrl : ∀ i, ∀ᵐ z ∂μ.restrict (A i), r z = l i) (hγ : 0 < γ) :
    let U := g.reference.plaque hu hp hv hinv hl he hit x₀ hc hi hd hs
    MapSection.FromMap (U.symbolic y) (μ.comap Subtype.val)
      (∃ b : ℝ, 0 < b ∧ Integrable (fun z => Real.exp (b * r z)) μ) γ := by
  intro U
  let _ := g.reference.measurable_futures.standardBorel
  obtain ⟨x⟩ := nonempty_of_measure_ne_zero (g.reference.future_mass.trans_ne one_ne_zero)
  have hlen := steps_agree (l := l) U rfl rfl rfl
  have hcommon := g.reference.lifted_common hu hp hv hinv hl he hit x₀ hc hi hd hs y
  have hinj := U.injective_labels y hε (fun u v n hn h => by
    rw [hlen]
    exact hsep u v n hn ((hcommon u v n).mp h))
  have hvar := U.variation y x ha hst (fun u v w n hn h => by
    rw [hlen]
    exact hun u v w n hn ((hcommon u v n).mp h))
  have hq := g.reference.lifted_law hu hp hv hinv hl he hit x₀ hc hi hd hs y
    (fun _ _ _ => Real.exp_pos _)
  have hk : 0 ≤ 2 * (4*K) * (1-β)⁻¹ + K := by
    have := d.constant
    have := sub_pos.mpr d.strict
    positivity
  have hb := Real.sqrt_pos.mpr d.positive
  have hb' : Real.sqrt β < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using d.strict)
  refine hq.from_map hinj hvar x (fun _ => futures.label x) 0 hk (distortion g d hu)
    hb hb' hγ hpos hlow hL ht ?_ ?_
  · exact g.reference.lifted_integrable hu hp hv hinv hl he hit x₀ hc hi hd hs y
      (φ := fun n => (n : ℝ)) hr (fun i => (hrl i).mono fun _ e => by rw [e])
  · rintro ⟨b,hb₀,hi'⟩
    exact ⟨b,hb₀,g.reference.lifted_integrable hu hp hv hinv hl he hit x₀ hc hi hd hs y
      (φ := fun n => Real.exp (b*n)) hi' (fun i => (hrl i).mono fun _ e => by rw [e])⟩

end Flows.Framework.PlaqueJacobian
