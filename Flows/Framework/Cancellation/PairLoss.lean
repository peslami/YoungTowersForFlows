module

public import Flows.Framework.Cancellation.WitnessReach

/-! # The two remainder measures at a common replacement -/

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
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
open ProbabilityTheory
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {α r : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω} [IsFiniteMeasure π₀]
    {p : Ω → (X × X) × (ℕ → ι)} {Λ : Ω → ℝ}
    {η β t γ₁ : ℝ}

open Boxes
variable {p : (X × X) × (ℕ → ι)}

/-- Remainder of a paired replacement.
Only a shared box contributes a density remainder. -/
def pairLoss (B : Boxes.Data X (ℕ → ι)) (j : Bool) (p : (X × X) × (ℕ → ι)) :
    Measure (ℕ → ι) := by
  classical
  exact if h : ∃ P ∈ B.boxes, p ∈ sameBox P then
    V.pastLoss h.choose.2 (pairEndpoint j p).1 (pairEndpoint (!j) p).1 else 0

/-- Remainder inside a box.
The first endpoint identifies the unique shared box. -/
theorem pairLoss_inside (h : Geometry ν μ Z weights D α r B) (j : Bool)
    {P : Set X × Set (ℕ → ι)} (hp : P ∈ B.boxes) (hx : p ∈ sameBox P) :
    V.pairLoss B j p = V.pastLoss P.2 (pairEndpoint j p).1 (pairEndpoint (!j) p).1 := by
  classical
  have he : ∃ Q ∈ B.boxes, p ∈ sameBox Q := ⟨P,hp,hx⟩
  have hu : he.choose = P := by
    by_contra hn
    exact Set.disjoint_left.mp (h.disjoint he.choose_spec.1 hp hn)
      (show (p.1.1,p.2) ∈ he.choose.1 ×ˢ he.choose.2 from
        ⟨he.choose_spec.2.1.1,he.choose_spec.2.2⟩) ⟨hx.1.1,hx.2⟩
  rw [pairLoss,dite_eq_left he,hu]

/-- Measurable remainder.
Use the measurable density on each shared box and zero
on the complement of their union. -/
theorem measurable_pairLoss (h : Geometry ν μ Z weights D α r B) (j : Bool) :
    Measurable (V.pairLoss B j) := by
  classical
  let F := fun (P : Set X × Set (ℕ → ι)) (p : (X × X) × (ℕ → ι)) =>
    V.pastLoss P.2 (pairEndpoint j p).1 (pairEndpoint (!j) p).1
  have hm (P) (hp : P ∈ B.boxes) : Measurable (F P) := by
    have ht := (V.measurable_commonPast (h.measurable P hp).2).2
    have hn : Measurable (fun p : (X × X) × (ℕ → ι) =>
        ((pairEndpoint j p).1,(pairEndpoint (!j) p).1)) :=
      (measurable_pairEndpoint j).fst.prodMk (measurable_pairEndpoint (!j)).fst
    simpa only [comp_def,uncurry,F] using ht.comp hn
  have hs (P) (hp : P ∈ B.boxes) : MeasurableSet (sameBox P) := by
    obtain ⟨h₁,h₂⟩ := h.measurable P hp
    exact (h₁.prod h₁).prod h₂
  intro A ha
  have he : V.pairLoss B j ⁻¹' A =
      (⋃ P ∈ B.boxes, sameBox P ∩ F P ⁻¹' A) ∪
        ((⋃ P ∈ B.boxes, sameBox P)ᶜ ∩ (fun _ => 0) ⁻¹' A) := by
    ext p
    simp only [mem_union,mem_inter_iff,mem_compl_iff,mem_iUnion,exists_prop,mem_preimage]
    constructor
    · intro hx
      by_cases hu : ∃ P ∈ B.boxes, p ∈ sameBox P
      · obtain ⟨P,hp,hy⟩ := hu
        rw [V.pairLoss_inside h j hp hy] at hx
        exact Or.inl ⟨P,hp,hy,hx⟩
      exact Or.inr ⟨hu,by rwa [pairLoss,dite_eq_right hu] at hx⟩
    rintro (⟨P,hp,hy,hx⟩|⟨hu,hx⟩)
    · rw [V.pairLoss_inside h j hp hy]
      exact hx
    rw [pairLoss,dite_eq_right hu]
    exact hx
  rw [he]
  exact (MeasurableSet.biUnion h.countable fun P hp => (hs P hp).inter (hm P hp ha)).union
    ((MeasurableSet.biUnion h.countable hs).compl.inter (measurable_const ha))

/-- Recovery at a continuing pair.
Adding the endpoint remainder before reinserting the
future restores the full replacement. -/
theorem pairLoss_add (h : Geometry T.ν V.E.m.snd Z weights D α r B) (j : Bool)
    (hp : p ∉ separatedPairs B) :
    (V.pairChoice B p + V.pairLoss B j p).map (Prod.mk (pairEndpoint j p).1) =
      V.replacePast B (pairEndpoint j p) := by
  classical
  by_cases hn : ∃ P ∈ B.boxes, p ∈ sameBox P
  · obtain ⟨P,hP,hx⟩ := hn
    have he : pairEndpoint j p ∈ P.1 ×ˢ P.2 := by
      cases j
      · exact ⟨hx.1.1,hx.2⟩
      exact ⟨hx.1.2,hx.2⟩
    rw [V.pairChoice_inside h hP hx,V.pairLoss_inside h j hP hx,V.replacePast_inside h hP he]
    have hs := (h.measurable P hP).2
    cases j
    · exact congrArg (Measure.map (Prod.mk p.1.1)) (V.commonPast_add hs p.1.1 p.1.2)
    rw [V.commonPast_comm]
    exact congrArg (Measure.map (Prod.mk p.1.2)) (V.commonPast_add hs p.1.2 p.1.1)
  have ho : p ∈ bothOutside B := by_contra fun he => hp ⟨hn,he⟩
  have he : pairEndpoint j p ∉ B.covered := by cases j; exact ho.1; exact ho.2
  rw [V.pairChoice_else hn,ite_eq_left ho,pairLoss,dite_eq_right hn,add_zero,
    V.replacePast_outside he,Measure.map_dirac' (f := Prod.mk (pairEndpoint j p).1) (measurable_const.prodMk measurable_id)]
  cases j <;> rfl

/-- Relative bound for either remainder.
The endpoint comparison holds for every box and remains
valid with zero remainder outside shared boxes. -/
theorem pairLoss_decay :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {B : Boxes.Data X (ℕ → ι)} {ν : Measure X}
      {μ : Measure (ℕ → ι)} {Z : Set X} {weights : Set (X → ℝ≥0∞)} {D α r : ℝ},
      Geometry ν μ Z weights D α r B → ∀ k : ℕ, ∀ p : (X × X) × (ℕ → ι),
      dist p.1.1 p.1.2 ≤ T.lam ^ k → ∀ j : Bool,
      (V.pairLoss B j p).map (Prod.mk (pairEndpoint j p).1) ≤
        ENNReal.ofReal (L * (T.lam ^ T.ζ)^k) • V.replacePast B (pairEndpoint j p) := by
  classical
  obtain ⟨L,hl,hu⟩ := V.pastLoss_decay
  refine ⟨L,hl,?_⟩
  intro B ν μ Z weights D α r h k p hd j
  by_cases hn : ∃ P ∈ B.boxes, p ∈ sameBox P
  · obtain ⟨P,hP,hx⟩ := hn
    have he : pairEndpoint j p ∈ P.1 ×ˢ P.2 := by
      cases j
      · exact ⟨hx.1.1,hx.2⟩
      exact ⟨hx.1.2,hx.2⟩
    have hm : Measurable (Prod.mk (pairEndpoint j p).1 : (ℕ → ι) → X × (ℕ → ι)) :=
      measurable_const.prodMk measurable_id
    rw [V.pairLoss_inside h j hP hx,V.replacePast_inside h hP he,
      ← Measure.map_smul _ hm.aemeasurable]
    apply Measure.map_mono _ hm
    have hw := hu k _ _ hd P.2 (h.measurable P hP).2
    cases j
    · exact hw.1
    exact hw.2
  rw [pairLoss,dite_eq_right hn,Measure.map_zero]
  exact bot_le

/-- Mass of the full replacement.
The point outside the boxes has mass one and the normalized
restriction inside has mass at most one. -/
theorem replacePast_mass (h : Geometry ν μ Z weights D α r B) (z : X × (ℕ → ι)) :
    V.replacePast B z univ ≤ 1 := by
  by_cases hz : z ∈ B.covered
  · obtain ⟨P,hP,hx⟩ := mem_iUnion₂.mp hz
    rw [V.replacePast_inside h hP hx,Measure.map_apply (f := Prod.mk z.1) (measurable_const.prodMk measurable_id)
      MeasurableSet.univ,preimage_univ]
    let _ : IsFiniteMeasure (V.E.K z.1) := ⟨by rw [V.E.normalized]; exact ENNReal.one_lt_top⟩
    by_cases he : V.E.K z.1 P.2 = 0
    · simp [pastMeasure,Measure.restrict_eq_zero.mpr he]
    exact (past_mass (pos_of_ne_zero he)).le
  rw [V.replacePast_outside hz,Measure.dirac_apply_of_mem (mem_univ _)]

end
end Flows.Framework.YoungStructure.Realization
