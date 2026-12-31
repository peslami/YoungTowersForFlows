module

public import Flows.Framework.Cancellation.VisitLoss

/-! # Growth of the normalized differences over a block of visits -/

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
variable {G : Boxes.Data X Y} {b ρ σ A : ℝ} {k : ℕ}
    {q : Measure ((X × X) × (ℕ → ι))}

/-- Visit measure.
Use the given visit weight without dividing by its integral. -/
def visitMeasure (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ) :=
  V.weightedBase (fun x => ENNReal.ofReal (H.w ε x))

/-- Finite visit measure.
The uniform integral bound for the weights applies to each
member of the family. -/
instance visitMeasure_finite (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ) :
    IsFiniteMeasure (V.visitMeasure H ε) := (V.weightedBase_visit H ⟨ε,rfl⟩).1

/-- Growth of the weight over a block.
Compose the weight with the future map once at each step
by mapping the weighted measure through the inverse return. -/
theorem visitMeasure_iterate (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ) (i : ℕ) :
    V.weightedBase ((fun x => ENNReal.ofReal (H.w ε x)) ∘ T.F^[i]) ≤
      ENNReal.ofReal (Real.exp (H.C*ε.val*i)) • V.visitMeasure H ε := by
  induction i with
  | zero => simp [visitMeasure]
  | succ i ih =>
    have he := V.visit_backward H ε ih
    rw [V.weightedBase_backward ((H.measurable ε).ennreal_ofReal.comp
      (T.strips.invariant.measurable.iterate i))] at he
    rw [iterate_succ,Nat.cast_succ,mul_add,mul_one,Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact he

/-- Comparison of squared norms.
Domination of base measures suffices because the same
height measure is used on both sides. -/
theorem productHeight_sq_le {A : Type*} [MeasurableSpace A] {m n : Measure A}
    {F : A → ℝ → ℝ} (hl : 0 ≤ L) (hm : n ≤ ENNReal.ofReal L • m)
    (hi : Integrable (fun z => uncurry F z ^ 2) (m.prod volume)) :
    productHeight n F ^ 2 ≤ L * productHeight m F ^ 2 := by
  have hp := Measure.prod_mono hm (le_refl (volume : Measure ℝ))
  rw [Measure.prod_smul_left] at hp
  have he := integral_mono_measure hp (Eventually.of_forall fun _ => sq_nonneg _)
    (hi.smul_measure (ENNReal.ofReal_ne_top (r := L)))
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hl] at he
  unfold productHeight
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact he

/-- Weighted bound for discarded profiles.
Use the loss identity before bounding the incoming weight.
The final discarded profile has the original visit weight. -/
theorem visit_losses (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (n k i : ℕ) (η : ℝ) (ht : 0 < t) :
    let m := V.visitMeasure H ε
    let W := fun j => V.entryDifference B v n j η t
    let d := fun x => ENNReal.ofReal (H.w ε x)
    productHeight m (W (k+i)) ^ 2 +
      (∑ e ∈ Finset.range i, productHeight (V.weightedBase (d ∘ T.F^[i-e-1]))
        (V.entryLoss B v n (k+e) η t) ^ 2) ≤
      Real.exp (H.C*ε.val*i) * productHeight m (W k) ^ 2 := by
  intro m W d
  let _ : IsFiniteMeasure (V.weightedBase d) := V.visitMeasure_finite H ε
  obtain ⟨hm,hb⟩ := V.entryDifference_bounds h hv n k η ht
  have hi := (HeightBound.product (m := m) hm hb (by positivity)).1
  exact (V.entry_losses h hv hc ha n k i η ht (H.measurable ε)
    (fun x => zero_le_one.trans (H.lower ε x))).symm.le.trans
      (productHeight_sq_le (Real.exp_pos _).le (V.visitMeasure_iterate H ε i) hi)

/-- Growth of a single increment.
Drop the nonnegative losses and allow a longer block
in the exponential bound. -/
theorem difference_growth (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (n k : ℕ) {i N : ℕ} (hi : i ≤ N) (η : ℝ) (ht : 0 < t) :
    let m := V.visitMeasure H ε
    let W := fun j => V.entryDifference B v n j η t
    productHeight m (W (k+i)) ≤
      Real.exp (H.C*ε.val*N) * productHeight m (W k) := by
  intro m W
  have he := V.visit_losses h H ε hv hc ha n k i η ht
  have hp := H.upper_pos
  have hε := ε.property.1
  have hw : 0 ≤ productHeight m (W k) := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq (Real.exp _),← Real.exp_add]
  refine (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
    (he.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)))
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))

/-- Growth of width.
The increment is arbitrary, so the same bound holds for
the supremum over the full interval. -/
theorem width_growth (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (n k : ℕ) {i N : ℕ} (hi : i ≤ N) (he : 0 ≤ η) (he' : η ≤ 1) :
    let A := fun j => V.entryWidth (V.visitMeasure H ε) B v n j η
    A (k+i) ≤ Real.exp (H.C*ε.val*N) * A k := by
  let _ : Nonempty (Ioc (0 : ℝ) 1) := ⟨⟨1,one_pos,le_rfl⟩⟩
  apply ciSup_le
  intro t
  exact (V.difference_growth h H ε hv hc ha n k hi η t.property.1).trans
    (mul_le_mul_of_nonneg_left
      ((V.entryWidth_bounds (m := V.visitMeasure H ε) h hv hc ha he he' n k).2 t t.property).2
      (Real.exp_pos _).le)

/-- Nonnegative width.
Use the increment one in the defining supremum. -/
theorem width_nonneg (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (n i : ℕ) (he : 0 ≤ η) (he' : η ≤ 1) :
    0 ≤ V.entryWidth (V.visitMeasure H ε) B v n i η :=
  (Real.sqrt_nonneg _).trans
    ((V.entryWidth_bounds (m := V.visitMeasure H ε) h hv hc ha he he' n i).2 1
      ⟨one_pos,le_rfl⟩).2

/-- Discounted widths across a block.
Earlier terms receive additional discount. For the new
indices use the width bound from the start of the block. -/
theorem envelope_block {A : ℕ → ℝ} {θ : ℝ} (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (ha : ∀ j, 0 ≤ A j) (hl : 1 ≤ L) (k i : ℕ)
    (hg : ∀ e ≤ i, A (k+e) ≤ L*A k) :
    widthEnvelope θ A (k+i) ≤ L * widthEnvelope θ A k := by
  have hk := widthEnvelope_self θ A k
  have hw := (ha k).trans hk
  apply Finset.sup'_le
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rcases le_total j k with h|h
  · have hs := widthEnvelope_ge θ A h
    refine le_trans ?_ (hs.trans (le_mul_of_one_le_left hw hl))
    rw [show k+i-j = i+(k-j) by omega,pow_add,mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg ht _) (ha j)) (pow_le_one₀ ht ht')
  have hx := hg (j-k) (by omega)
  rw [Nat.add_sub_of_le h] at hx
  exact (mul_le_of_le_one_left (ha j) (pow_le_one₀ ht ht')).trans
    (hx.trans (mul_le_mul_of_nonneg_left hk (zero_le_one.trans hl)))

/-- Growth of the width envelope.
The growth factor is uniform over every prefix of the block. -/
theorem visit_envelope_growth (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (n k : ℕ) {i N : ℕ} (hi : i ≤ N) (he : 0 ≤ η) (he' : η ≤ 1)
    {θ : ℝ} (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    let A := fun j => V.entryWidth (V.visitMeasure H ε) B v n j η
    widthEnvelope θ A (k+i) ≤ Real.exp (H.C*ε.val*N) * widthEnvelope θ A k := by
  have hp := H.upper_pos
  have hε := ε.property.1
  exact envelope_block ht ht' (fun j => V.width_nonneg h H ε hv hc ha n j he he')
    (Real.one_le_exp (by positivity)) k i
    fun _ hj => V.width_growth h H ε hv hc ha n k (hj.trans hi) he he'

end
end Flows.Framework.YoungStructure.Realization
