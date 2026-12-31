module

public import Flows.Anosov.Records.RecordsScaleSum
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod

/-! # The displacement measure from a stopping family -/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal Function
noncomputable section
namespace Flows.Anosov.Records
variable {X I : Type} [MeasurableSpace X] {ν : Measure X}

/-- Stopping family.
Specify the disjoint pieces covering the chosen subset up to null sets. -/
structure Stopping (ν : Measure X) (I : Type) where
  Y : Set X
  piece : I → Set X
  measurable : MeasurableSet Y
  pos : 0 < ν Y
  sets : ∀ i, MeasurableSet (piece i)
  positive : ∀ i, 0 < ν (piece i)
  disjoint : Pairwise (AEDisjoint ν on piece)
  cover : ∀ᵐ x ∂ν, x ∈ Y → ∃ i, x ∈ piece i

section
open Stopping
variable (P : Stopping ν I)

/-- Piece coefficient.
Normalize the intersection with the chosen subset by its total mass. -/
def Stopping.weight (i : I) := ν (P.piece i ∩ P.Y) * (ν P.Y)⁻¹
/-- Normalized restriction.
Restrict to the entire stopping piece. -/
def Stopping.arc (i : I) := (ν (P.piece i))⁻¹ • ν.restrict (P.piece i)

/-- Triple measure.
Integrate the two coordinates against the same product of normalized restrictions and fix the multiplier. -/
def Stopping.triples (M : ℝ) : Measure (X × X × ℝ) :=
  Measure.sum fun i => P.weight i •
    ((P.arc i).prod (P.arc i)).map (fun p => (p.1,p.2,M))

variable [IsFiniteMeasure ν]

/-- Mass of a normalized restriction.
Use positivity and finiteness of each piece. -/
theorem Stopping.arc_mass (i : I) : P.arc i univ = 1 := by
  rw [arc,smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel (P.positive i).ne' (measure_ne_top _ _)]

/-- Finiteness of each restriction.
Apply the mass identity. -/
theorem Stopping.arc_finite (i : I) : IsFiniteMeasure (P.arc i) :=
  ⟨by rw [P.arc_mass]; exact ENNReal.one_lt_top⟩

/-- Sum of the coefficients.
Use the disjoint covering on the chosen subset. -/
theorem Stopping.weight_sum [Countable I] : ∑' i, P.weight i = 1 := by
  have hd : Pairwise (AEDisjoint ν on fun i => P.piece i ∩ P.Y) := by
    intro i j hij
    exact measure_mono_null (inter_subset_inter inter_subset_left inter_subset_left)
      (P.disjoint hij)
  have he : (⋃ i, P.piece i ∩ P.Y) =ᵐ[ν] P.Y := by
    filter_upwards [P.cover] with x hx
    rw [mem_iUnion]
    exact ⟨fun ⟨_,hi⟩ => hi.2,fun hy =>
      (hx hy).elim fun i hi => ⟨i,hi,hy⟩⟩
  unfold weight
  rw [ENNReal.tsum_mul_right,← measure_iUnion₀ hd
    (fun i => ((P.sets i).inter P.measurable).nullMeasurableSet),measure_congr he,
    ENNReal.mul_inv_cancel P.pos.ne' (measure_ne_top _ _)]

/-- Mass of the triple measure.
Sum the unit masses with the normalized coefficients. -/
theorem Stopping.triples_mass [Countable I] (M : ℝ) : P.triples M univ = 1 := by
  rw [triples,Measure.sum_apply _ MeasurableSet.univ,← P.weight_sum]
  refine tsum_congr fun i => ?_
  have := P.arc_finite i
  have hm : Measurable (fun p : X × X => (p.1,p.2,M)) := by fun_prop
  rw [smul_apply,smul_eq_mul,Measure.map_apply hm MeasurableSet.univ,
    preimage_univ,← univ_prod_univ,Measure.prod_prod,P.arc_mass,one_mul,mul_one]

end

end Flows.Anosov.Records
