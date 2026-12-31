import Flows.Billiards3D.Towers.WordDomain

/-! # Full branches of the first return on the supported rectangle -/

open Set Billiard3D Real MeasureTheory
noncomputable section
namespace Flows.Billiards3D.Section
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}

/-- For Lemma 21.1. Supported return branches. The inverse branch and
the update on the past are total maps. The first return identities hold at
every supported future in each strip and every past. -/
structure Branches (A : Block S) (R : Steps S) [MetricSpace A.I] [MetricSpace A.J]
    (ι : Type) (γ : ℝ) (k : ℕ) where
  countable : Countable ι
  n : ι → ℕ
  positive : ∀ i, 1 ≤ n i
  spacing : ∀ i, k ≤ n i
  strip : ι → Set A.first.support
  measurable : ∀ i, MeasurableSet (strip i)
  mass : ∀ i, 0 < Support.core A.first (strip i)
  cover : ∀ᵐ x ∂Support.core A.first, x ∈ ⋃ i, strip i
  disjoint : Pairwise (fun i j => Disjoint (strip i) (strip j))
  F : A.first.support → A.first.support
  inv : ι → A.first.support → A.first.support
  e : ι → A.J → A.J
  invariant : MeasurePreserving F (Support.core A.first) (Support.core A.first)
  inv_meas : ∀ i, Measurable (inv i)
  e_meas : ∀ i, Measurable (e i)
  inside : ∀ i x, inv i x ∈ strip i
  right : ∀ i x, F (inv i x) = x
  left : ∀ i x, x ∈ strip i → inv i (F x) = x
  hit : ∀ i x, x ∈ strip i → ∀ y, A.hit R.next (x.val,y) = n i
  revisit : ∀ i x, x ∈ strip i → ∀ y, A.revisit R.next (x.val,y) = ((F x).val,e i y)
  future : ∀ i x x', dist (inv i x) (inv i x') ≤ exp (-γ*n i)*dist x x'
  past : ∀ i y y', dist (e i y) (e i y') ≤ exp (-γ*n i)*dist y y'

namespace Coded
variable [BorelSpace M] {z : Orbit T} {β C lam γ K : ℝ} {n₀ N k : ℕ}
    (d : Coded S z β n₀ N C lam) (R : Steps S)

/-- Spacing of a nonempty positive-index strip. -/
theorem word_spacing (h₃ : d.block.Spaced k) {w : ReturnWord T} {v : d.block.J}
    {x : d.block.I} (hx : x ∈ d.strip R v w) (hw : 1 ≤ w.1) : k ≤ w.1 := by
  apply h₃.2 (x,v) w.1 hw
  rw [← d.next_hit R (d.strip_hit R h₃ hx v)]
  exact (d.block.chart _).property

/-- For Lemma 21.1. First-return words on the support.
First choose a past used to label all words. For each positive word
select a representative whose inverse branch preserves the support. -/
theorem branches (hγ : 0 < γ) {H : d.block.I × d.block.J → ℝ}
    (h₁ : d.block.Q1 H K) (hK : 0 < K) (h₃ : d.block.Spaced k) (v : d.block.J) :
    letI := d.futureMetric hγ
    letI := d.pastMetric hγ
    Nonempty (Branches d.block R (d.Positive R v) γ k) := by
  let := d.futureMetric hγ
  let := d.pastMetric hγ
  have := d.future_borel hγ
  have := d.future_compact hγ
  have : NeZero d.block.first := ⟨fun h => by
    have hu := h₁.2.2.1
    rw [h,FunLike.coe_zero,Pi.zero_apply] at hu
    exact zero_ne_one hu⟩
  obtain ⟨u,hu⟩ := (show ∀ᵐ x ∂d.block.first, x ∈ d.block.first.support from
    Measure.support_mem_ae).exists
  let u₀ : d.block.first.support := ⟨u,hu⟩
  have hs (i : d.Positive R v) := d.select R hγ h₁ hK h₃ v i.val i.property
  choose a ha hm using (fun i => (hs i).2)
  let F := fun x : d.block.first.support => Support.cut d.block.first u₀ (d.nextFuture R v x.val)
  let inv := fun (i : d.Positive R v) (x : d.block.first.support) =>
    (⟨d.inverseFuture R v (a i) x.val,hm i x.property⟩ : d.block.first.support)
  have hg (x : d.block.first.support) (hx : d.nextFuture R v x.val ∈ d.block.first.support) :
      (F x).val = d.nextFuture R v x.val :=
    congrArg Subtype.val (Support.cut_val d.block.first u₀ ⟨_,hx⟩)
  have he (i : d.Positive R v) (x : d.block.first.support) :=
    d.inverse_strip R h₃ (ha i) (hs i).1 x.val
  have hi (i : d.Positive R v) (x : d.block.first.support) :
      inv i x ∈ d.band R v i.val := ⟨(he i x).1,(he i x).2.symm ▸ x.property⟩
  refine ⟨{
    countable := inferInstance
    n := fun i => i.val.1
    positive := fun i => (hs i).1
    spacing := fun i => d.word_spacing R h₃ (ha i) (hs i).1
    strip := fun i => d.band R v i.val
    measurable := fun i => d.band_meas R v i.val
    mass := fun i => i.property.trans_eq (d.band_mass R h₃ v i.val).symm
    cover := d.band_cover R h₃ v
    disjoint := d.band_disjoint R v
    F := F
    inv := inv
    e := fun i => d.nextPast R (a i)
    invariant := (Support.cut_mass d.block.first u₀).comp
      ((d.future_preserves R h₃ v).comp (Support.inclusion d.block.first))
    inv_meas := fun i => ((d.inverseFuture_meas R v (a i)).comp measurable_subtype_coe).subtype_mk
    e_meas := fun i => d.nextPast_meas R (a i)
    inside := hi
    right := fun i x => Subtype.ext ((hg _ (hi i x).2).trans (he i x).2)
    left := ?_
    hit := fun _ _ hx => d.strip_hit R h₃ hx.1
    revisit := ?_
    future := fun i x x' => d.inverse_bound R hγ h₁ h₃ (ha i) (hs i).1 x.val x'.val
    past := fun i => d.past_bound R hγ h₃ (ha i)
  }⟩
  · intro i x hx
    apply Subtype.ext
    change d.inverseFuture R v (a i) (F x).val = x.val
    rw [hg x hx.2]
    exact d.inverse_after R h₃ (ha i) (hs i).1 hx.1
  intro i x hx y
  rw [hg x hx.2]
  exact d.product_return R h₃ (ha i) hx.1 y

end Coded
end Flows.Billiards3D.Section
