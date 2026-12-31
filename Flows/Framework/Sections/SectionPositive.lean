module

public import Flows.Framework.Sections.SectionSupport

/-! # All positive words at once -/

@[expose] public section
open Set Function MeasureTheory Real
open scoped Classical
noncomputable section
namespace Flows.Framework
variable {S X Y : Type*} [MeasurableSpace S]

namespace SectionAgreement
variable {A : SectionAgreement S}

namespace Product
variable {D : A.Product X Y} {f : S → S} {n : ℕ}
    {x z u w : X} {y v y' v' : Y}
variable [MeasurableSpace X] [MeasurableSpace Y] {i : ℕ × ℕ}
    {μ : Measure S} {ν : Measure X} {m : Measure Y}
open Filter Topology

/-- Positive words. Retain exactly the positive
strips from the countable family. -/
def Positive (D : A.Product X Y) (f : S → S) (ν : Measure X) :=
  {i : ℕ × ℕ // 0 < ν (D.strip f i)}

instance : Countable (D.Positive f ν) := by unfold Positive; infer_instance
instance : MeasurableSpace (D.Positive f ν) := ⊤
instance : MeasurableSingletonClass (D.Positive f ν) := ⟨fun _ => trivial⟩

/-- Coverage by positive words. There are countably
many possible discarded strips. -/
theorem Equivalent.positive_cover [IsFiniteMeasure μ] (h : D.Equivalent μ ν m)
    (hf : D.Saturated f) (hs : MeasurePreserving f μ μ) :
    ∀ᵐ x ∂ν, ∃ i : D.Positive f ν, x ∈ D.strip f i.val := by
  have he (i : ℕ × ℕ) : ∀ᵐ x ∂ν, x ∈ D.strip f i → 0 < ν (D.strip f i) := by
    by_cases hi : 0 < ν (D.strip f i)
    · exact Eventually.of_forall fun _ _ => hi
    exact (measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp (le_of_not_gt hi))).mono
      fun _ hx h' => (hx h').elim
  filter_upwards [h.cover hf hs,ae_all_iff.mpr he] with x hx hh
  obtain ⟨i,hi⟩ := hx
  exact ⟨⟨i,hh i hi⟩,hi⟩

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- Distinct image pasts. Two returns with a common
terminal point have the same departure time by minimality. -/
theorem common_arrival (hf : Injective f) {i j : ℕ × ℕ} (b : D.Branch f i)
    (b' : D.Branch f j) (he : b.past y = b'.past v) : i = j := by
  have hm {p q : X} {w z : Y} {m n : ℕ} (hh : D.First f p w m)
      (he : f^[m] (D.point (p,w)) = f^[n] (D.point (q,z))) (hn : 0 < n) : m ≤ n := by
    by_contra! hlt
    have hx : f^[m-n] (D.point (p,w)) = D.point (q,z) := by
      apply hf.iterate n
      rw [← iterate_add_apply,Nat.add_sub_of_le hlt.le,he]
    have := hh.2 (show m-n ∈ {j : ℕ | 0 < j ∧ f^[j] (D.point (p,w)) ∈ range D.point}
      from ⟨by omega,(q,z),hx.symm⟩)
    omega
  let t := D.base.1
  have hg := b.hit t y
  rw [he,← b'.hit] at hg
  have hh := le_antisymm (hm (b.first t y) hg (by omega))
    (hm (b'.first t v) hg.symm (by omega))
  rw [hh] at hg
  have ht := (Prod.mk.inj (D.inj ((hf.iterate _) hg))).1
  apply unique_word (show b.back t ∈ D.strip f i by rw [← b.covers]; exact mem_range_self t)
  rw [ht,← b'.covers]
  exact mem_range_self t

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Branches on the support. The underlying word
has the same section length before and after the restriction. -/
structure Kept (D : A.Product X Y) (f : S → S) (ν : Measure X) where
  word : ∀ i : D.Positive f ν, D.Branch f i.val
  maps : ∀ i, MapsTo (word i).back ν.support ν.support
  meas : ∀ i, MeasurableEmbedding (word i).back
  stable : ∀ i, MeasurableEmbedding (word i).past
  full : ∀ i, ν (D.strip f i.val \ (word i).back '' ν.support) = 0
  cover : ∀ᵐ x ∂ν, ∃ i : D.Positive f ν, x ∈ D.strip f i.val

/-- Simultaneous choice. Countably many restricted
branches suffice and all their past maps remain defined on all pasts. -/
theorem kept [IsFiniteMeasure μ] (h : D.Equivalent μ ν m) (hf : D.Saturated f)
    (hs : MeasurePreserving f μ μ) (hi : Injective f) (hr : A.Reindexes f)
    (hm : ∀ i : D.Positive f ν, ∀ b : D.Branch f i.val, Continuous b.back ∧
      MeasurableEmbedding b.back ∧ MeasurableEmbedding b.past) : Nonempty (D.Kept f ν) := by
  have hb (i : D.Positive f ν) : Nonempty (D.Branch f i.val) :=
    hf.branch hi hr (nonempty_of_measure_ne_zero i.property.ne')
  let b := fun i => Classical.choice (hb i)
  refine ⟨⟨b,?_,fun i => (hm i (b i)).2.1,fun i => (hm i (b i)).2.2,?_,
    h.positive_cover hf hs⟩⟩
  · intro i
    obtain ⟨hc,hb,he⟩ := hm i (b i)
    exact (b i).preserves h hi hs hb he i.property hc
  · intro i
    obtain ⟨_,hb,he⟩ := hm i (b i)
    exact (b i).full h hi hs hb he i.property

end Product
end SectionAgreement
end Flows.Framework
