module

public import Flows.Framework.Criteria.CylinderData

/-! # The tail of the one-symbol diameters -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Flows.Framework.YoungStructure
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {width : List ι → ℝ} {b c : ℝ}

/-- Strip sizes from an exponential integral.
The lower bound on a strip is tested at each of its points.
The exponent is the exponential integral rate divided by b. -/
theorem strip_size_tail (ht : T.ExponentialTail) (hc : 0 < c) (hb : 0 < b)
    (hw : ∀ i x, x ∈ T.A i → c * Real.exp (-b * T.B.timeS x) ≤ width [i]) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      T.ν (⋃ i, ⋃ (_ : width [i] < s), T.A i) ≤ ENNReal.ofReal (C*s^κ) := by
  obtain ⟨a,ha,hi⟩ := ht
  let κ := a/b
  have hk : 0 < κ := div_pos ha hb
  let J := ∫ x, Real.exp (a * T.B.timeS x) ∂T.ν
  refine ⟨max 1 J / c^κ,κ,by positivity,hk,fun s hs _ => ?_⟩
  have hp := Real.rpow_pos_of_pos (div_pos hs hc) κ
  refine ((hi.mul_const ((s/c)^κ)).measure_le_integral (Eventually.of_forall fun x =>
    mul_nonneg (Real.exp_pos _).le hp.le) ?_).trans ?_
  · intro x hx
    obtain ⟨i,hsi,hx⟩ := mem_iUnion₂.mp hx
    have he := Real.rpow_le_rpow (Real.exp_pos _).le
      ((le_div_iff₀' hc).mpr ((hw i x hx).trans hsi.le)) hk.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    rw [← Real.exp_mul,← Real.exp_add,Real.one_le_exp_iff]
    unfold κ
    field_simp
    linarith
  rw [integral_mul_const]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (le_max_right 1 J) hp.le).trans_eq ?_
  rw [Real.div_rpow hs.le hc.le]
  ring

/-- Finitely many strips.
Below their minimum diameter the union is empty. -/
theorem finite_strip_size_tail (T : YoungStructure ψ X Y ι) [Finite ι]
    (hw : ∀ i, 0 < width [i]) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      T.ν (⋃ i, ⋃ (_ : width [i] < s), T.A i) ≤ ENNReal.ofReal (C*s^κ) := by
  let _ := Fintype.ofFinite ι
  have hh : ∃ a : ℝ, 0 < a ∧ ∀ i, a ≤ width [i] := by
    cases isEmpty_or_nonempty ι with
    | inl h => exact ⟨1,one_pos,isEmptyElim⟩
    | inr h =>
      obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => width [i])
        Finset.univ_nonempty
      exact ⟨_,hw i,fun j => hi j (Finset.mem_univ _)⟩
  obtain ⟨a,ha,hl⟩ := hh
  refine ⟨a⁻¹,1,inv_pos.mpr ha,one_pos,fun s hs _ => ?_⟩
  rcases le_total a s with he | he
  · refine (measure_mono (subset_univ _)).trans ?_
    rw [T.mass,Real.rpow_one,ENNReal.one_le_ofReal,inv_mul_eq_div,one_le_div ha]
    exact he
  have h₀ (i : ι) : ¬width [i] < s := not_lt.mpr (he.trans (hl i))
  simp [h₀]

end Flows.Framework.YoungStructure
