module

public import Flows.Framework.Sections.SectionGridCubes

/-! # Borel readings on retained label sets -/

@[expose] public section
open Flows.Framework.SectionCube (Tests)

open Real MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Flows.Framework.SectionGrid
open Sizes
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {S : Surface M} {A : Region S}
    {d : ℕ} {K κ e b δ c D C ρ s N β r a : ℝ}
    {U : CoordinatesMap d S K} {X : A.I → Axis d} {Y : A.J → Axis d}
    {u v : Fin d → ℝ} {I : Set A.I} {J : Set A.J} {H : A.I × A.J → ℝ}

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {R : P × Q → M} {T : P → P → Q → Q → ℝ} {L : ℝ}

/-- Extension from a measurable part of a projection. -/
theorem restrict_reading {Z : Type*} [MeasurableSpace Z] {F : P → Axis d}
    {W : Set P} {V : Set Z} {i : Z → P} (hi : Measurable i)
    (hf : Measurable fun x : W => F x.val) (hv : MeasurableSet V) (hh : ∀ x ∈ V, i x ∈ W) :
    ∃ G : Z → Axis d, Measurable G ∧ ∀ x ∈ V, G x = F (i x) := by
  let j : V → W := fun x => ⟨i x.val,hh x x.property⟩
  have hj : Measurable j := (hi.comp measurable_subtype_coe).subtype_mk
  obtain ⟨G,hg,he⟩ := (MeasurableEmbedding.subtype_coe hv).exists_measurable_extend
    (hf.comp hj) (fun _ => ⟨0⟩)
  exact ⟨G,hg,fun x hx => congrFun he ⟨x,hx⟩⟩

namespace Region.Inclusion
variable (B : A.Inclusion R T)
include B


omit [MetricSpace M] in
/-- The retained points belong to the original product. -/
theorem original : A.Q ⊆ range R := by
  intro x hx
  let z := A.chart.symm ⟨x,hx⟩
  refine ⟨(B.i z.1,B.j z.2),(B.point _ _).symm.trans ?_⟩
  change (A.chart z).val = x
  simp [z]

/-- Transfer from the open cube.
The enlarged cube contains the original closed cube. Only measurable
parts of the projections are used to extend its coordinate functions. -/
theorem readings [BorelSpace M] (hS : admissible S ⊆ carrier S)
    (h : U.SmallRectangles R T κ a C L) (hk : 1 ≤ K) (hq : A.Density H D)
    (he : 0 < e) {p : Space d} {W : Set (Space d)} (hp : cube p e ⊆ W)
    (hw : U.Readings R T κ L (2*e) W)
    (h₁ : L*(2*e)^(1+κ) ≤ e^(1+κ/2)) (h₂ : L*(2*e)^(2+κ) ≤ e^(2+κ/2)) :
    ∃ f X Y I J, A.Patch U p (κ/2) e f X Y I J := by
  have hu := B.original.trans h.inside
  obtain ⟨I,J,hI,hJ,hi,hj,hm⟩ := patch_fibers hq (measurable_patch hS hk hu p e)
  let V := (U.coord ∘ R) ⁻¹' W
  have hs (x : A.I × A.J) (hx : x ∈ A.patch U p e) : (B.i x.1,B.j x.2) ∈ V := by
    change U.coord (R _) ∈ W
    rw [← B.point]
    exact hp hx
  have hx : ∀ x ∈ I, B.i x ∈ Prod.fst '' V := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := hi hx
    exact ⟨_,hs z hz,rfl⟩
  have hy : ∀ y ∈ J, B.j y ∈ Prod.snd '' V := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hj hy
    exact ⟨_,hs z hz,rfl⟩
  obtain ⟨f,X,Y,hX,hY,ht,ha⟩ := hw
  obtain ⟨F,hF,hf⟩ := restrict_reading B.fst hX hI hx
  obtain ⟨G,hG,hg⟩ := restrict_reading B.snd hY hJ hy
  refine ⟨f,F,G,I,J,hk,he,hI,hJ,hF,hG,hm,?_,?_⟩
  · intro x h₃ y h₄
    refine ⟨hu (A.chart _).property,?_⟩
    rw [B.point,hf x h₃,hg y h₄]
    exact (ht _ (hx x h₃) _ (hy y h₄)).trans
      (h₁.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  intro x h₃ z h₄ y h₅ v h₆ _
  rw [B.circuit,hf x h₃,hf z h₄,hg y h₅,hg v h₆]
  exact (ha _ (hx x h₃) _ (hx z h₄) _ (hy y h₅) _ (hy v h₆)).trans
    (h₂.trans (le_mul_of_one_le_left (by positivity) (by nlinarith)))

end Region.Inclusion
end Flows.Framework.SectionGrid
end
