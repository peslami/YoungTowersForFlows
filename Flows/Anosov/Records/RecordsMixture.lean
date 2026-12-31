module

public import Flows.Anosov.Records.RecordsDestination

/-! # Weighted sum over preceding records -/

@[expose] public section
open Real Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
variable {X J : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {ι : J → Type}
    (D : ∀ j, Stopping ν (ι j)) (M a : J → ℝ) {Q : J → Set X} {E : Set X} {m : ℝ}

/-- Weighted measure.
Sum the measures on triples with the specified coefficients. -/
def mixture : Measure (X × X × ℝ) :=
  Measure.sum fun j => ENNReal.ofReal (a j) • (D j).triples (M j)

/-- Agreement of both coordinates.
Compare the marginals with the same multiplier condition. -/
theorem mixture_equal (he : MeasurableSet E) (m : ℝ) :
    mixture D M a (E ×ˢ univ ×ˢ Ici m) = mixture D M a (univ ×ˢ E ×ˢ Ici m) := by
  rw [mixture,Measure.sum_apply _ (he.prod (MeasurableSet.univ.prod measurableSet_Ici)),
    Measure.sum_apply _ (MeasurableSet.univ.prod (he.prod measurableSet_Ici))]
  refine tsum_congr fun j => ?_
  simp only [smul_apply,(D j).equal_marginals (M j) he measurableSet_Ici]

/-- Selecting large multipliers.
Restrict the sum to indices satisfying the threshold. -/
theorem mixture_select (he : MeasurableSet E) (m : ℝ) :
    mixture D M a (E ×ˢ univ ×ˢ Ici m) =
    ∑' j : {i | m ≤ M i}, ENNReal.ofReal (a j) *
      (D j).triples (M j) (E ×ˢ univ ×ˢ Ici m) := by
  classical
  rw [mixture,Measure.sum_apply _ (he.prod (MeasurableSet.univ.prod measurableSet_Ici))]
  simp only [smul_apply,smul_eq_mul]
  symm
  refine tsum_subtype_eq_of_support_subset (s := {i | m ≤ M i})
    (f := fun j => ENNReal.ofReal (a j) * (D j).triples (M j) (E ×ˢ univ ×ˢ Ici m)) ?_
  intro i h
  by_contra hn
  apply h
  dsimp only
  rw [(D i).read (M i) he MeasurableSet.univ measurableSet_Ici,ite_eq_right (show M i ∉ Ici m from hn),mul_zero]

/-- Single contribution.
Use the normalized measure of the assigned subset. -/
theorem weighted_piece [∀ j, Countable (ι j)] (he : MeasurableSet E) (hp : ∀ j i, (D j).piece i ⊆ Q j)
    (ha : ∀ j, 0 ≤ a j) (m : ℝ) (j : J) :
    ENNReal.ofReal (a j) * (D j).triples (M j) (E ×ˢ univ ×ˢ Ici m) ≤
    ENNReal.ofReal ((a j / ν.real (D j).Y) * ν.real (Q j ∩ E)) := by
  have hy : 0 < ν.real (D j).Y :=
    ENNReal.toReal_pos (D j).pos.ne' (measure_ne_top _ _)
  refine (mul_le_mul_of_nonneg_left ((D j).marginal_le (M j) he measurableSet_Ici (hp j))
    bot_le).trans_eq ?_
  rw [ENNReal.ofReal_mul (div_nonneg (ha j) hy.le),ENNReal.ofReal_div_of_pos hy,
    Measure.real,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _),div_eq_mul_inv]
  ac_rfl

end Flows.Anosov.Records
