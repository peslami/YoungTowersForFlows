module

public import Flows.Framework.ReturnMaps.MapProof
public import Flows.Framework.ReturnMaps.UniqueCore

/-! # A single return index on the original strips

A point in two strips would have the same return length in both.
Injectivity of the map and the product coordinates then identifies
the two whole inverse branches. This gives pointwise uniqueness
without shrinking the domain of infinite futures.
-/

@[expose] public section
open MeasureTheory Set Function Filter Topology
namespace Flows.Framework.PlaqueJacobian
open Tower Past
variable {X Y ι S M : Type*} [MeasurableSpace X]
    {B : BranchData X Y ι} {F : X → X} {A : ι → Set X}
    {μ : Measure X} {ν : ι → Measure X} {p : X × Y → S}
    {f : S → S} {l : ι → ℕ} {r : X → ℕ}

/-- One index on overlapping strips.
A single past suffices to compare the arrival coordinates and
then both inverse branches above every target future. -/
theorem unique_of_index {J H : ι → X → ℝ} (g : PlaqueJacobian B F A μ ν J H)
    (y : Y) (hp : Injective p) (hf : Injective f)
    (hit : ∀ i x, x ∈ A i → ∀ v, f^[l i] (p (x,v)) = p (F x,B.stable i v))
    (hr : ∀ i x, x ∈ A i → r x = l i) :
    futures.UniqueStrip F A := by
  intro x _ i j hi hj
  have hn : l i = l j := (hr i x hi).symm.trans (hr j x hj)
  have hy : B.stable i y = B.stable j y := by
    have he := hit i x hi y
    rw [hn,hit j x hj y] at he
    exact congrArg Prod.snd (hp he.symm)
  have eq (z : X) : B.inverse i z = B.inverse j z := by
    have he : f^[l i] (p (B.inverse i z,y)) = f^[l i] (p (B.inverse j z,y)) := by
      rw [hit i _ (g.inside i z),hn,hit j _ (g.inside j z),g.right,g.right,hy]
    exact congrArg Prod.fst (hp (hf.iterate (l i) he))
  by_contra h
  have hz := g.reference.inverse_null (fun _ _ => Real.exp_pos _) i
    ((g.sets i).inter (g.sets j)) (g.disjoint h)
  have he : B.inverse i ⁻¹' (A i ∩ A j) = univ := by
    exact eq_univ_of_forall fun z => ⟨g.inside i z,by rw [eq]; exact g.inside j z⟩
  rw [he,g.mass] at hz
  exact one_ne_zero hz

variable [StandardBorelSpace X] [MetricSpace X] [MeasurableSpace S] [MetricSpace S]
    [MeasurableSpace M] [MetricSpace M] [BorelSpace M] [TopologicalSpace.SeparableSpace M]
    [MeasurableSpace ι] [Countable ι] [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSingletonClass ι] [MetricSpace Y] [MeasurableSpace Y] [CompactSpace Y]
    [BorelSpace Y] {ψ : BorelFlow M} {P : SectionMap ψ S}
    {J : ι → X → Y → ℝ} {H : Y → Y → X → ℝ}
    {K β C α c L γ : ℝ} {y : Y} {prev : S → S}

/-- For Proposition 2.9. Map construction on all infinite futures.
The return index agrees pointwise with the length on every strip.
The contraction and roof hypotheses are imposed on the original
coordinates, before passing to the symbolic past. -/
theorem maps_of_index
    (g : PlaqueJacobian B F A μ ν (fun i x => J i x y) (fun i => H (B.stable i y) y))
    (d : Cocycle F A B.stable J H K β)
    (hp : Measurable p) (hi : Injective p) (hv : Measurable prev) (hinv : LeftInverse prev P.f)
    (hl : ∀ i, 0 < l i) (he : ∀ i, Continuous (B.stable i))
    (hit : ∀ i x, x ∈ A i → ∀ v, P.f^[l i] (p (x,v)) = p (F x,B.stable i v))
    (x₀ : X) (hc : Continuous fun v => p (x₀,v))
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
    (hr : Integrable (fun z => (r z : ℝ)) μ)
    (hrl : ∀ i z, z ∈ A i → r z = l i) (hγ : 0 < γ) :
    ∃ hu : futures.UniqueStrip F A,
      let U := g.reference.plaque hu hp hv hinv hl he hit x₀ hc
        (fun _ _ e => congrArg Prod.snd (hi e)) hd hs
      MapSection.FromMap (U.symbolic y) (μ.comap Subtype.val)
        (∃ b : ℝ, 0 < b ∧ Integrable (fun z => Real.exp (b * r z)) μ) γ := by
  refine ⟨g.unique_of_index y hi hinv.injective hit hrl,?_⟩
  exact g.maps d _ hp hv hinv hl he hit x₀ hc (fun _ _ e => congrArg Prod.snd (hi e))
    hd hs hε hsep ha hst hun hpos hlow hL ht hr
    (fun i => (ae_restrict_mem (g.sets i)).mono (hrl i)) hγ

end Flows.Framework.PlaqueJacobian
