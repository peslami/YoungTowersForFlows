module

public import Flows.Framework.Towers.YoungStructure
public import Flows.Framework.Towers.CountAgreement
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Invariant rectangles and measurable arrival sets

On each strip fix a future coordinate for which the return map is
injective on a conull set of past coordinates. The image of this
set under the past branch is Borel by the Lusin–Souslin theorem.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- For Lemma 2.6. Rectangle data. The coordinates have the two
stated marginals. The return is injective on a conull set. The bounds
on the density beyond strict positivity enter the estimates separately. -/
structure RectangleLaw (B : BranchData X Y ι) (F : X → X) (A : ι → Set X)
    (R : X × Y → X × Y) (μ : Measure X) (ν : Measure Y) (m : Measure (X × Y))
    (H : X × Y → ℝ) : Prop where
  fst : MeasurePreserving Prod.fst m μ
  snd : MeasurePreserving Prod.snd m ν
  density : m = (μ.prod ν).withDensity (fun p => ENNReal.ofReal (H p))
  measurable : Measurable H
  positive : ∀ p, 0 < H p
  sets : ∀ i, MeasurableSet (A i)
  cover : ∀ᵐ x ∂μ, x ∈ ⋃ i, A i
  mass : ∀ i, μ (A i) ≠ 0
  disjoint : Pairwise (onFun (AEDisjoint μ) A)
  separate : Pairwise (onFun (AEDisjoint ν) (fun i => range (B.stable i)))
  future : Measurable F
  past : ∀ i, Measurable (B.stable i)
  inverse : ∀ i, Measurable (B.inverse i)
  inside : ∀ i x, B.inverse i x ∈ A i
  right : ∀ i x, F (B.inverse i x) = x
  left : ∀ i x, x ∈ A i → B.inverse i (F x) = x
  branch : ∀ i, ∀ᵐ p ∂m, p.1 ∈ A i → R p = (F p.1,B.stable i p.2)
  invariant : MeasurePreserving R m m
  injective : ∃ s, (∀ᵐ p ∂m, p ∈ s) ∧ InjOn R s

namespace RectangleLaw
variable {B : BranchData X Y ι} {F : X → X} {A : ι → Set X}
    {R : X × Y → X × Y} {μ : Measure X} {ν : Measure Y} {m : Measure (X × Y)}
    {H : X × Y → ℝ} (D : RectangleLaw B F A R μ ν m H)
include D

/-- Future factor. Coverage gives the factor relation
on a conull set. -/
theorem factor [Countable ι] : ∀ᵐ p ∂m, (R p).1 = F p.1 := by
  filter_upwards [D.fst.quasiMeasurePreserving.ae D.cover,ae_all_iff.mpr D.branch] with p hp hb
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  exact congrArg Prod.fst (hb i hi)

/-- Invariant future marginal. Project invariance
onto the first coordinate. -/
theorem future_invariant [Countable ι] : MeasurePreserving F μ μ := by
  refine ⟨D.future,?_⟩
  calc
    μ.map F = m.map (F ∘ Prod.fst) := by
      rw [← Measure.map_map D.future measurable_fst,D.fst.map_eq]
    _ = m.map (Prod.fst ∘ R) := Measure.map_congr (D.factor.mono fun _ h => h.symm)
    _ = μ := (D.fst.comp D.invariant).map_eq

variable [SFinite ν] [StandardBorelSpace Y]

/-- Borel arrival cores. Each past branch is
injective on a conull Borel set of past coordinates. Its image
is a Borel subset of the entire arrival set. -/
theorem core (i : ι) : ∃ W : Set Y, MeasurableSet W ∧ W ⊆ range (B.stable i) ∧
    ∀ᵐ y ∂ν, B.stable i y ∈ W := by
  obtain ⟨s,hs,hinj⟩ := D.injective
  let T := {p : X × Y | p ∈ s ∧ (p.1 ∈ A i → R p = (F p.1,B.stable i p.2))}
  have ht : ∀ᵐ p ∂m, p ∈ T := hs.and (D.branch i)
  rw [D.density,ae_withDensity_iff D.measurable.ennreal_ofReal] at ht
  have he : ∀ᵐ p ∂μ.prod ν, p ∈ T :=
    ht.mono fun p h => h (ENNReal.ofReal_pos.mpr (D.positive p)).ne'
  have hf := Measure.ae_ae_of_ae_prod he
  have hx : ∃ x ∈ A i, ∀ᵐ y ∂ν, (x,y) ∈ T := by
    by_contra h
    apply D.mass i
    refine measure_mono_null ?_ (ae_iff.mp hf)
    exact fun ⦃x⦄ hx hh => h ⟨x,hx,hh⟩
  obtain ⟨x,hx,hy⟩ := hx
  let N := toMeasurable ν {y | (x,y) ∉ T}
  have hn : ν N = 0 := (measure_toMeasurable _).trans (ae_iff.mp hy)
  have hg (y : Y) (h : y ∈ Nᶜ) : (x,y) ∈ T :=
    by_contra fun hh => h (subset_toMeasurable ν _ hh)
  have hi : InjOn (B.stable i) Nᶜ := by
    intro y hu v hv h
    exact congrArg Prod.snd (hinj (hg y hu).1 (hg v hv).1
      (by rw [(hg y hu).2 hx,(hg v hv).2 hx]; simp [h]))
  refine ⟨_,(measurableSet_toMeasurable ν _).compl.image_of_measurable_injOn
    (D.past i) hi,image_subset_range _ _,?_⟩
  exact (show ∀ᵐ y ∂ν, y ∉ N from ae_iff.mpr (by simpa using hn)).mono
    fun y h => mem_image_of_mem _ h

end RectangleLaw
end Flows.Framework
