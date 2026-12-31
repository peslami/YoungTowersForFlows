module

public import Flows.Framework.Plaques.HeightVariation
public import Flows.Framework.Plaques.LevelValue

/-! # Open intervals for the level estimates -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
namespace Realization
open Past Tower
variable (V : T.Realization)
open scoped ENNReal
noncomputable section
local notation "Z" => (X × (ℕ → ι)) × ℝ
open NaturalExtension
variable {f : M → ℝ} {K α L A : ℝ}

/-- Interior of a level.
Use the original negative height for the orbit estimates. -/
def interiorLevel (i : ℕ) (y : ℕ → ι) :=
  Ioo (max (-V.previousTime y) (-(i:ℝ)-1)) (-(i:ℝ))

/-- Interior containment.
The interior has length at most one and lies strictly after departure. -/
theorem interior_subset (i : ℕ) (y : ℕ → ι) :
    V.interiorLevel i y ⊆ Ioo (-V.previousTime y) 0 ∧
    V.interiorLevel i y ⊆ Icc (-(i:ℝ)-1) (-(i:ℝ)-1+1) := by
  have hn := Nat.cast_nonneg (α := ℝ) i
  constructor <;> rintro s ⟨hl,hu⟩ <;> rw [max_lt_iff] at hl <;>
    constructor <;> linarith

/-- Unweighted restriction.
The density factor is kept separate for the future estimate. -/
def levelCut (f : M → ℝ) (i : ℕ) (y : ℕ → ι) (x : X) : ℝ → ℝ :=
  (V.interiorLevel i y).indicator (fun s => f (ψ.act s (T.u (x,V.π y))))

/-- Choice of endpoint.
Only the lower endpoint can distinguish the two representatives. -/
theorem level_ae (f : M → ℝ) (i : ℕ) (y : ℕ → ι) (x : X) :
    ∀ᵐ s ∂(volume : Measure ℝ), V.levelValue f i y x s =
      V.E.H x y * V.levelCut f i y x (s-i) := by
  filter_upwards [volume.ae_ne (max (-1) ((i:ℝ)-V.previousTime y))] with s hs
  have he : s ∈ levelWindow (V.previousTime y) i ↔ s-i ∈ V.interiorLevel i y := by
    simp only [levelWindow,interiorLevel,mem_Ico,mem_Ioo,le_iff_lt_or_eq]
    simp only [Ne.symm hs,or_false,max_lt_iff]
    constructor <;> rintro ⟨⟨_,_⟩,_⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  by_cases h : s ∈ levelWindow (V.previousTime y) i
  · simp only [levelValue,levelCut,indicator_of_mem h,indicator_of_mem (he.mp h)]
  simp only [levelValue,levelCut,indicator_of_notMem h,indicator_of_notMem (mt he.mpr h),mul_zero]

/-- Support. A radius of two includes the lower
endpoint even for a full level. -/
theorem level_support (f : M → ℝ) (i : ℕ) (y : ℕ → ι) (x : X) (s : ℝ) (hs : 2 ≤ |s|) :
    V.levelValue f i y x s = 0 := by
  apply indicator_of_notMem
  rintro ⟨hl,hu⟩
  rw [max_le_iff] at hl
  rcases le_abs.mp hs with h | h <;> linarith

end
end Realization
end YoungStructure
end Flows.Framework
