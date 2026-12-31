module

public import Flows.Framework.ReturnMaps.FutureChange
public import Flows.Framework.ReturnMaps.PlaqueContraction
public import Flows.Framework.ReturnMaps.PlaqueRoof

/-! # Restriction of the geometric rectangle to infinite futures -/

@[expose] public section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*} [MeasurableSpace X] {B : BranchData X Y ι}
    {F : X → X} {A : ι → Set X} {μ : Measure X} {q : ι → X → ℝ}
variable {S M : Type*} [MetricSpace S] [MeasurableSpace S] [MeasurableSpace M]
    [MeasurableSpace ι] [Countable ι] [MetricSpace Y] [MeasurableSpace Y] [CompactSpace Y]
    {ψ : BorelFlow M} {P : SectionMap ψ S}

namespace ReferenceLaw
variable (g : ReferenceLaw B q F A μ) (hu : futures.UniqueStrip F A)
    {p : X × Y → S} {prev : S → S} {l : ι → ℕ}
    (hp : Measurable p) (hv : Measurable prev) (hinv : LeftInverse prev P.f)
    (hl : ∀ i, 0 < l i) (he : ∀ i, Continuous (B.stable i))
    (hit : ∀ i x, x ∈ A i → ∀ y, P.f^[l i] (p (x,y)) = p (F x,B.stable i y))
    (x₀ : X) (hc : Continuous fun y => p (x₀,y)) (hi : Injective fun y => p (x₀,y))
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (hs : ∀ z y v n, dist (P.f^[n] (p (z,y))) (P.f^[n] (p (z,v))) ≤ δ n)

/-- Restricted geometric section. Forward
contraction is measured on the original section. The chart
need only be an embedding on one compact arrival plaque for the
construction of the stable projection. -/
noncomputable def plaque : PlaqueSection P (futures F A) Y ι where
  F := futures.shift
  label := futures.label
  pre := g.preFuture
  length := l
  point z := p (z.1.val,z.2)
  stable := ShrinkingPlaque.ofForward he hl (pre := B.inverse)
    (fun i x y => (hit i _ (g.inside i x) y).trans (by rw [g.right])) x₀ hc hi hd hs
  prev := prev
  inverse := hinv
  past := hv
  future := (g.future.comp measurable_subtype_coe).subtype_mk
  symbol := g.future_label hu
  chart := hp.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  positive := hl
  inside i x := hu _ (g.preFuture i x).property _ _ (futures.inside _) (g.inside i x)
  right i x := Subtype.ext (g.right i x)
  hit x y := hit _ _ (futures.inside x) y

variable [BorelSpace Y] [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSingletonClass ι]

/-- Quotient weights after symbolic lifting.
Only positivity on the retained futures is required. -/
theorem lifted_law (y : Y) (hq : ∀ i x, x ∈ futures F A → 0 < q i x) :
    MapSection.QuotientLaw ((g.plaque hu hp hv hinv hl he hit x₀ hc hi hd hs).symbolic y)
      (μ.comap Subtype.val) (fun i x => q i x.val) where
  mass := g.future_mass
  positive i x := hq i x x.property
  measurable i := (g.measurable i).comp measurable_subtype_coe
  change i f hf := by
    change (∫⁻ x in {x : futures F A | futures.label x = i}, f x ∂μ.comap Subtype.val) = _
    rw [futures.fiber hu i]
    exact g.future_change i f hf

/-- Common cylinders. The two restricted label
sequences agree through the first n departures exactly when the
corresponding original iterates share a strip at each step. -/
theorem lifted_common (y : Y) (x z : futures F A) (n : ℕ) :
    ((g.plaque hu hp hv hinv hl he hit x₀ hc hi hd hs).symbolic y).common x z n ↔
      ∀ j < n, ∃ i, F^[j] x.val ∈ A i ∧ F^[j] z.val ∈ A i := by
  have h (v : futures F A) (j : ℕ) : (futures.shift^[j] v).val = F^[j] v.val := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact congrArg F ih
  change (∀ j < n, futures.label (futures.shift^[j] x) =
    futures.label (futures.shift^[j] z)) ↔ _
  constructor
  · intro e j hj
    rw [← h,← h]
    refine ⟨_,futures.inside _,?_⟩
    rw [e j hj]
    exact futures.inside _
  · intro e j hj
    obtain ⟨i,hx,hz⟩ := e j hj
    rw [← h] at hx hz
    exact (hu _ (futures.shift^[j] x).property _ i (futures.inside _) hx).trans
      (hu _ (futures.shift^[j] z).property _ i (futures.inside _) hz).symm

/-- Length integrals. A function of section
length transfers from the original plaque. This includes the
length itself and exponentials of the length. -/
theorem lifted_integrable (y : Y) {r : X → ℝ} {φ : ℕ → ℝ}
    (hr : Integrable r μ) (hr' : ∀ i, ∀ᵐ x ∂μ.restrict (A i), r x = φ (l i)) :
    let D := (g.plaque hu hp hv hinv hl he hit x₀ hc hi hd hs).symbolic y
    Integrable (fun x => φ (D.length (D.label x))) (μ.comap Subtype.val) := by
  intro D
  have ha : ∀ᵐ x ∂μ, ∀ i, x ∈ A i → r x = φ (l i) :=
    ae_all_iff.mpr fun i => (ae_restrict_iff' (g.sets i)).mp (hr' i)
  apply (g.future_integrable hr).congr
  filter_upwards [g.inclusion_futures.quasiMeasurePreserving.ae ha] with x hx
  exact hx _ (futures.inside x)

end ReferenceLaw
end Flows.Framework
