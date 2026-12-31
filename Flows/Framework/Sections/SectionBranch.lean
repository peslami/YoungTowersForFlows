module

public import Flows.Framework.Sections.SectionWords

/-! # Full branches of the section return -/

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
variable {i : ℕ × ℕ}

/-- A full return branch. Its two maps move the
terminal future backward and the initial past forward. -/
structure Branch (D : A.Product X Y) (f : S → S) (i : ℕ × ℕ) where
  back : X → X
  past : Y → Y
  covers : range back = D.strip f i
  first : ∀ x y, D.First f (back x) y (i.1+1)
  hit : ∀ x y, f^[i.1+1] (D.point (back x,y)) = D.point (x,past y)

/-- Arrival coordinates. There is one terminal future
for each departure in the word and one terminal past for each initial
past, common to all departures in the word. -/
theorem Saturated.arrival (h : D.Saturated f) (hr : A.Reindexes f)
    (hi : (D.strip f i).Nonempty) :
    ∃ e : Y → Y, ∀ x ∈ D.strip f i, ∃ u, ∀ y,
      f^[i.1+1] (D.point (x,y)) = D.point (u,e y) := by
  obtain ⟨z,hz⟩ := hi
  obtain ⟨⟨w,v⟩,hv⟩ := hz.1.1.2
  choose e he using h.forward hz.1.1.1 hv.symm
  refine ⟨e,?_⟩
  intro x hx
  obtain ⟨⟨u,a⟩,hu⟩ := hx.1.1.2
  refine ⟨u,fun y => ?_⟩
  obtain ⟨b,hb⟩ := h.forward hx.1.1.1 hu.symm y
  rw [hb,arrival_past hr hb (he y) (same_word hx hz y)]

/-- Full branch for each nonempty word. Pull each
terminal future back using saturation, then use injectivity of the
section map to obtain the entire strip. -/
theorem Saturated.branch (h : D.Saturated f) (hf : Injective f) (hr : A.Reindexes f)
    (hi : (D.strip f i).Nonempty) : Nonempty (D.Branch f i) := by
  obtain ⟨e,he⟩ := h.arrival hr hi
  obtain ⟨x,hx⟩ := hi
  obtain ⟨u,hu⟩ := he x hx
  choose b hb hb' ha using h.pullback hf hr hx.1 (hu D.base.2)
  have hs (z : X) : b z ∈ D.strip f i := by
    have hh := ha z
    rw [Nat.cast_succ,← A.future_eq] at hh
    exact ⟨hb' z,hh.symm.trans hx.2⟩
  refine ⟨⟨b,e,?_,fun z y => h.first (hb' z) y,?_⟩⟩
  · refine Subset.antisymm (range_subset_iff.mpr hs) ?_
    intro z hz
    obtain ⟨v,hv⟩ := he z hz
    exact ⟨v,(Prod.mk.inj (D.inj ((hf.iterate _) ((hb v).trans (hv D.base.2).symm)))).1⟩
  intro z y
  obtain ⟨v,hv⟩ := he _ (hs z)
  obtain rfl := (Prod.mk.inj (D.inj ((hb z).symm.trans (hv D.base.2)))).1
  exact hv y

namespace Branch
variable (b : D.Branch f i)

/-- Injectivity. Read the two coordinates in the return
identity, using invertibility of the section only for the past map. -/
theorem injective (hf : Injective f) : Injective b.back ∧ Injective b.past := by
  constructor
  · intro x z he
    have h := b.hit x D.base.2
    rw [he,b.hit] at h
    exact (Prod.mk.inj (D.inj h.symm)).1
  intro y v he
  have h := b.hit D.base.1 y
  rw [he,← b.hit] at h
  exact (Prod.mk.inj (D.inj ((hf.iterate _) h))).2

/-- Metric bounds on a branch. Both maps contract by the
exponential of minus the rate times the entire first-return length. -/
theorem contracts (hf : Injective f) (hr : A.Reindexes f) {lam : ℝ} (hl : 0 < lam) :
    let _ := D.futureMetric hl
    let _ := D.pastMetric hl
    (∀ x z, dist (b.back x) (b.back z) ≤ exp (-lam*(i.1+1:ℕ)) * dist x z) ∧
    (∀ y v, dist (b.past y) (b.past v) ≤ exp (-lam*(i.1+1:ℕ)) * dist y v) :=
  ⟨fun x z => D.inverse_contract hl hf hr (b.hit x D.base.2) (b.hit z D.base.2),
    fun y v => D.forward_contract hl hr (b.hit D.base.1 y) (b.hit D.base.1 v)⟩

end Branch
end Product
end SectionAgreement
end Flows.Framework
