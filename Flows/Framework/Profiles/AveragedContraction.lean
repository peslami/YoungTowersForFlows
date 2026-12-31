module

public import Flows.Framework.Profiles.StableAverage

/-! # Exponential contraction averaged over the future coordinate -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
    {f g : M → ℝ} {a b K L C β δ ζ r : ℝ} {p q : M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}


omit [MeasurableSpace M] in
/-- Bounds on a unit test. Both contributions
to the Lipschitz norm are nonnegative. -/
theorem UnitLip.control (h : UnitLip g) : HolderControl g 1 1 := by
  obtain ⟨a,b,ha,hb,hs,hu,hv⟩ := h
  refine ⟨zero_le_one,fun x => ?_,fun x y => ?_⟩
  · rw [Real.norm_eq_abs]
    exact (hu x).trans (by linarith)
  rw [Real.norm_eq_abs,Real.rpow_one]
  exact (hv x y).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

namespace YoungStructure

/-- Measurable squared difference. Hold both
stable coordinates fixed while integrating in elapsed time. -/
theorem measurable_difference (T : YoungStructure ψ X Y ι) (hg : UnitLip g)
    (y v : Y) (t : ℝ) :
    Measurable (fun x => orbitDifference ψ g (T.b (x,y)) (T.b (x,v)) t t) := by
  let _ := T.phase_borel
  have hm (w : Y) : Measurable fun p : X × ℝ => g (ψ.act (p.2+t) (T.b (p.1,w))) :=
    (hg.control.continuous zero_lt_one).measurable.comp (ψ.measurable.comp
      ((measurable_snd.add measurable_const).prodMk
        (T.stable_origin.comp (measurable_fst.prodMk measurable_const))))
  exact ((continuous_abs.measurable.comp ((hm y).sub (hm v))).pow_const
    (2 : ℕ)).stronglyMeasurable.integral_prod_right'.measurable

/-- Uniform squared difference.
The length of the integration interval is one. -/
theorem difference_bound [BorelSpace M] (hg : UnitLip g) (p q : M) (t : ℝ) :
    orbitDifference ψ g p q t t ≤ 4 := by
  have hi := hg.control.orbit_integrable zero_lt_one ψ p q t t
  let μ := (volume : Measure ℝ).restrict (Ico 0 1)
  have hu : μ.real univ = 1 := by simp [μ,Measure.real,Real.volume_Ico]
  have hv : Integrable (fun _ => (4:ℝ)) μ :=
    integrableOn_const (by simp [Real.volume_Ico])
  refine le_trans (integral_mono hi hv ?_) ?_
  · intro s
    have hb (x : M) : |g x| ≤ 1 := by simpa using hg.control.bound x
    exact (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add (hb _) (hb _))) 2).trans (by norm_num)
  · rw [integral_const,hu,one_smul]

/-- Averaged stable contraction. The rate is uniform
in both stable coordinates, the unit test and nonnegative time. -/
theorem averaged_contraction (ht : T.ExponentialTail) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ g, UnitLip g → ∀ y v : Y, ∀ t : ℝ, 0 ≤ t →
      Integrable (fun x => orbitDifference ψ g (T.b (x,y)) (T.b (x,v)) t t) T.ν ∧
      (∫ x, orbitDifference ψ g (T.b (x,y)) (T.b (x,v)) t t ∂T.ν) ≤ D * Real.exp (-c*t) := by
  let _ := T.phase_borel
  obtain ⟨V⟩ := T.realize
  obtain ⟨c,D,hc,hD,h⟩ := V.count_average ht
  refine ⟨c,D,hc,hD,fun g hg y v t ht =>
    h t ht _ (T.measurable_difference hg y v t)
      (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun _ => difference_bound hg _ _ _)
      (fun x => T.estimates.stable g hg x y v t ht)⟩

end YoungStructure
end Flows.Framework
