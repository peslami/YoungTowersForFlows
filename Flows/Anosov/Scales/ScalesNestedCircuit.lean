module

public import Flows.Anosov.Scales.ScalesNestedWidths
public import Flows.Anosov.Scales.ScalesChoose

/-! # Circuit comparison for nested bands -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n m : ℕ} {l l' x y C : ℝ}
    {Q : Band P n l} {R : Band P' n l'}

variable {D : Band P m l} {E : Band P' m l'} {V : Volume M} {B δ T : ℝ}

/-- Positions in the terminal interval.
Use the reversed stable fraction of the smaller interval. -/
theorem Within.positions (hd : Within Q D) (hq : Paired Q R) :
    ∃ i ∈ Icc R.c R.d, ∃ j ∈ Icc R.c R.d,
      circuit Q R i j Q.c Q.d = D.whole ∧
      |R.fraction i j| = (D.b-D.a)/(Q.b-Q.a) ∧
      |j-i| ≤ (4/(exp (-P'.D)/exp P'.D)) * ((D.b-D.a)/(Q.b-Q.a)) := by
  have ha := hd.horizontal (left_mem_Icc.mpr D.hor.le)
  have hb := hd.horizontal (right_mem_Icc.mpr D.hor.le)
  rw [← hq.horizontal] at ha hb
  obtain ⟨i,hi,he⟩ := ha
  obtain ⟨j,hj,hf⟩ := hb
  obtain ⟨hu,hu'⟩ := R.subinterval hi hj
  rw [he,hf,hq.widths.1,abs_of_pos (sub_pos.mpr D.hor)] at hu'
  refine ⟨i,hi,j,hj,?_,hu',?_⟩
  · rw [circuit,he,hf,Band.whole,hd.chart,hd.bottom,hd.top]
  have ht := R.stable_diameter (left_mem_Icc.mpr R.ver.le) (right_mem_Icc.mpr R.ver.le)
  rw [abs_of_pos (sub_pos.mpr R.ver)] at ht
  have hr := sub_pos.mpr R.ver
  have hu'' := (le_div_iff₀' (by positivity : 0 < exp (-P'.D)/exp P'.D)).mpr
    (hu.trans_eq hu')
  refine ((div_le_iff₀ hr).mp hu'').trans ?_
  exact (mul_le_mul_of_nonneg_left ht
    (div_nonneg (div_nonneg (sub_nonneg.mpr D.hor.le) (sub_nonneg.mpr Q.hor.le))
      (by positivity))).trans_eq (by ring)

/-- Nested circuit bound.
Apply the main term and error estimates on the larger passage. -/
theorem nested_circuit (P : Parameters A) (P' : Parameters A.backward)
    (h : Reference A V) (T : ℝ) (hl : 0 < l) (hl' : 0 < l') (hB : 0 ≤ B)
    (he : P.q * exp (2*δ) < 1) (he' : P'.q * exp (2*δ) < 1) :
    ∃ K > 0, ∀ n m (Q : Band P n l) (D : Band P m l), Within Q D →
    ∀ R : Band P' n l', Paired Q R → Q.bothEnds h B δ T →
      let η := min P.α P'.α
      let w := Q.b-Q.a
      let s := R.b-R.a
      let r := (D.b-D.a)/w
      r*|Q.whole| ≤ K*(|D.whole|+(w+s)) ∧
      |D.whole| ≤ K*scale w s Q.whole*r^η := by
  obtain ⟨C,hC,hf⟩ := main_term P P' h T hl hl' hB he he'
  let A₀ := 4/(exp (-P'.D)/exp P'.D)
  let η := min P.α P'.α
  have ha : 0 < A₀ := by unfold A₀; positivity
  have hη : 0 < η := lt_min P.interval P'.interval
  have hη' : η ≤ 1 := (min_le_left _ _).trans (P.smaller.trans P.unit).le
  let K := max (max 1 (16*C)) (4*C*A₀^η)
  have hk : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hk' : 16*C ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hk'' : 4*C*A₀^η ≤ K := le_max_right _ _
  refine ⟨K,zero_lt_one.trans_le hk,?_⟩
  intro n m Q D hd R hq hg _ w s r
  obtain ⟨i,hi,j,hj,ht,hr,hij⟩ := hd.positions hq
  have hc := left_mem_Icc.mpr Q.ver.le
  have hd' := right_mem_Icc.mpr Q.ver.le
  obtain ⟨h₁,h₂⟩ := hf n Q R hq hg _ hi _ hj _ hc _ hd'
  rw [ht,Q.unit,mul_one] at h₁
  rw [ht] at h₂
  have h₃ : |orientation Q R * Q.whole| = |Q.whole| := by
    simpa only [Band.whole,hq.signed] using hq.absolute
  have hw : 0 ≤ w := sub_nonneg.mpr Q.hor.le
  have hs : 0 ≤ s := sub_nonneg.mpr R.hor.le
  have hp := add_nonneg hw hs
  have hr' : 0 ≤ r := div_nonneg (sub_nonneg.mpr D.hor.le) hw
  constructor
  · have hu := projected_lower hr.ge h₃ (R.power hη hη' hi hj)
      (Q.power hη hη' hc hd') (by positivity) hC.le hw hs h₁
    rw [mul_add K]
    exact hu.trans (add_le_add (le_mul_of_one_le_left (abs_nonneg _) hk)
      (mul_le_mul_of_nonneg_right hk' hp))
  have hp' : 0 ≤ scale w s Q.whole := add_nonneg hp (abs_nonneg _)
  have h₄ : |j-i|^η ≤ A₀^η*r^η :=
    (rpow_le_rpow (abs_nonneg _) hij hη.le).trans_eq (mul_rpow ha.le hr')
  calc
    _ ≤ C * scale w s Q.whole * |j-i|^η * |Q.d-Q.c|^η := h₂
    _ ≤ C * scale w s Q.whole * (A₀^η*r^η) * 4 := by
      have h₅ := Q.power hη hη' hc hd'
      gcongr
    _ = 4*C*A₀^η * scale w s Q.whole * r^η := by ring
    _ ≤ _ := by gcongr

end Flows.Anosov.Scales
