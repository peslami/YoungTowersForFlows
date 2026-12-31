module

public import Flows.Framework.Cancellation.SymbolicBoxes

/-! # Measurable simultaneous replacement of a pair of pasts -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
open Boxes
variable {D : Boxes.Data X Y} {Z : Set X} {W : Set (X → ℝ≥0∞)}
    {C α β b r : ℝ} {x z : X} {y v : ℕ → ι}
variable {B : Boxes.Data X (ℕ → ι)} {p : (X × X) × (ℕ → ι)}

/-- Pairs in a common box.
Both futures belong to the first factor and the common
past belongs to the second factor. -/
def sameBox (P : Set X × Set (ℕ → ι)) : Set ((X × X) × (ℕ → ι)) :=
  (P.1 ×ˢ P.1) ×ˢ P.2

/-- Pairs outside the boxes.
Both endpoints must be uncovered to continue unchanged. -/
def bothOutside (B : Boxes.Data X (ℕ → ι)) : Set ((X × X) × (ℕ → ι)) :=
  {p | (p.1.1,p.2) ∉ B.covered ∧ (p.1.2,p.2) ∉ B.covered}

/-- Common transition of the past.
Use the density minimum in a shared box, keep the common
past off the boxes and give stopped pairs zero mass. -/
def pairChoice (B : Boxes.Data X (ℕ → ι)) (p : (X × X) × (ℕ → ι)) :
    Measure (ℕ → ι) := by
  classical
  exact if h : ∃ P ∈ B.boxes, p ∈ sameBox P then V.commonPast h.choose.2 p.1.1 p.1.2
    else if p ∈ bothOutside B then Measure.dirac p.2 else 0

/-- Choice on a shared box.
Pairwise disjointness identifies the chosen box. -/
theorem pairChoice_inside (hg : Geometry T.ν V.E.m.snd Z W C α r B)
    {P : Set X × Set (ℕ → ι)} (hp : P ∈ B.boxes) (hx : p ∈ sameBox P) :
    V.pairChoice B p = V.commonPast P.2 p.1.1 p.1.2 := by
  classical
  have h : ∃ Q ∈ B.boxes, p ∈ sameBox Q := ⟨P,hp,hx⟩
  have he : h.choose = P := by
    by_contra hn
    exact Set.disjoint_left.mp (hg.disjoint h.choose_spec.1 hp hn)
      (show (p.1.1,p.2) ∈ h.choose.1 ×ˢ h.choose.2 from
        ⟨h.choose_spec.2.1.1,h.choose_spec.2.2⟩) ⟨hx.1.1,hx.2⟩
  rw [pairChoice,dite_eq_left h,he]

/-- Choice without a shared box.
Only pairs outside both covered sets retain their mass. -/
theorem pairChoice_else (hn : ¬ ∃ P ∈ B.boxes, p ∈ sameBox P) :
    V.pairChoice B p = by
      classical
      exact if p ∈ bothOutside B then Measure.dirac p.2 else 0 := by
  classical
  rw [pairChoice,dite_eq_right hn]

/-- Measurable common transition.
Decompose each inverse image over the countable family
of shared boxes and its complement. -/
theorem measurable_pairChoice (hg : Geometry T.ν V.E.m.snd Z W C α r B) :
    Measurable (V.pairChoice B) := by
  classical
  have hc : MeasurableSet B.covered :=
    MeasurableSet.biUnion hg.countable fun P hp =>
      (hg.measurable P hp).1.prod (hg.measurable P hp).2
  have ho : MeasurableSet (bothOutside B) :=
    (hc.compl.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).inter
      (hc.compl.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let g := fun p : (X × X) × (ℕ → ι) =>
    if p ∈ bothOutside B then Measure.dirac p.2 else 0
  have hm : Measurable g :=
    Measurable.ite ho (Measure.measurable_dirac.comp measurable_snd) measurable_const
  have hs (P) (hp : P ∈ B.boxes) : MeasurableSet (sameBox P) := by
    obtain ⟨h₁,h₂⟩ := hg.measurable P hp
    exact (h₁.prod h₁).prod h₂
  intro A ha
  have he : V.pairChoice B ⁻¹' A =
      (⋃ P ∈ B.boxes, sameBox P ∩ (fun q => V.commonPast P.2 q.1.1 q.1.2) ⁻¹' A) ∪
      ((⋃ P ∈ B.boxes, sameBox P)ᶜ ∩ g ⁻¹' A) := by
    ext q
    by_cases h : ∃ P ∈ B.boxes, q ∈ sameBox P
    · constructor
      · intro hq
        obtain ⟨P,hp,hx⟩ := h
        exact Or.inl (mem_iUnion₂.mpr ⟨P,hp,hx,by
          change V.pairChoice B q ∈ A at hq
          rw [V.pairChoice_inside hg hp hx] at hq
          exact hq⟩)
      rintro (h₁|h₂)
      · obtain ⟨P,hp,hx,ha'⟩ := mem_iUnion₂.mp h₁
        change V.pairChoice B q ∈ A
        rw [V.pairChoice_inside hg hp hx]
        exact ha'
      exact (h₂.1 (mem_biUnion h.choose_spec.1 h.choose_spec.2)).elim
    have hn : q ∉ ⋃ P ∈ B.boxes, sameBox P := by
      intro ht
      obtain ⟨P,hp,hx⟩ := mem_iUnion₂.mp ht
      exact h ⟨P,hp,hx⟩
    have hu : q ∉ ⋃ P ∈ B.boxes, sameBox P ∩ (fun p => V.commonPast P.2 p.1.1 p.1.2) ⁻¹' A := by
      intro hh
      obtain ⟨P,hp,hx,_⟩ := mem_iUnion₂.mp hh
      exact h ⟨P,hp,hx⟩
    simp only [mem_union,hu,mem_inter_iff,mem_compl_iff,hn,not_false_eq_true,
      true_and,false_or,mem_preimage,V.pairChoice_else h,g]
  rw [he]
  exact (MeasurableSet.biUnion hg.countable fun P hp => (hs P hp).inter
    (((V.measurable_commonPast (hg.measurable P hp).2).1.comp measurable_fst) ha)).union
      ((MeasurableSet.biUnion hg.countable hs).compl.inter (hm ha))

/-- Bound on the continuing mass.
The common part and the unchanged point each have mass
at most one. -/
theorem pairChoice_mass (hg : Geometry T.ν V.E.m.snd Z W C α r B)
    (p : (X × X) × (ℕ → ι)) : V.pairChoice B p univ ≤ 1 := by
  by_cases h : ∃ P ∈ B.boxes, p ∈ sameBox P
  · obtain ⟨P,hp,hx⟩ := h
    rw [V.pairChoice_inside hg hp hx]
    exact V.commonPast_mass (hg.measurable P hp).2 _ _
  rw [V.pairChoice_else h]
  split <;> simp

/-- Admissible continuing steps.
The entire common transition on the symbolic boxes obeys
the pair estimates almost everywhere. -/
theorem pairChoice_step (hg : Geometry T.ν V.stableMeasure Z W C α r D)
    (hf : Follows T.B V.stableMeasure D C b β r x z)
    (hy : V.PairReady D C b β r x z y) :
    ∀ᵐ v ∂V.pairChoice (V.symbolicBoxes D) ((x,z),y), V.PairStep D C b β r x z y v := by
  by_cases h : ∃ P ∈ (V.symbolicBoxes D).boxes, ((x,z),y) ∈ sameBox P
  · obtain ⟨Q,hq,hx⟩ := h
    rw [V.pairChoice_inside (V.symbolic_geometry hg) hq hx]
    obtain ⟨P,hp,rfl⟩ := hq
    exact V.commonPast_step hg hy hf hp hx.1.1 hx.1.2 hx.2
  rw [V.pairChoice_else h]
  let _ := T.symbols
  split
  · rw [ae_dirac_eq]
    exact hy.keep hf
  simp

end
end Flows.Framework.YoungStructure.Realization
