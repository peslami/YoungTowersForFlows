module

public import Flows.Framework.Sections.SectionVersion
public import Flows.Framework.Profiles.AveragedContraction

/-! # Late section observations at the stable origins -/

@[expose] public section
open Set Function MeasureTheory Real
open scoped Classical ENNReal
noncomputable section
namespace Flows.Framework
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MeasurableSpace X] [MeasurableSpace Y] {ψ : BorelFlow M}
    {D : RectangleReturn ψ X Y ι} {H : Alignment D} {K c L ζ : ℝ}

/-- Late observations. Use the case of half-length
one in (Q8). The displacement translates the first section point back
relative to the second. -/
def Alignment.Late (H : Alignment D) (c K : ℝ) : Prop :=
  ∀ x y v g, UnitLip g → ∀ t : ℝ, K ≤ t →
    (∫ s in Ico (-1:ℝ) 1,
      |g (ψ.act (t+s) (D.point (x,v))) -
       g (ψ.act (t+s-H.s x y v) (D.point (x,y)))|^2) ≤ K*exp (-c*(t-K))

variable [BorelSpace M]

/-- Stable origins. Apply late observations at the
time shifted by the displacement at the second past. At earlier times
the unit bound suffices. -/
theorem Alignment.Late.stable (h : H.Late c K) (hc : 0 < c) (hk : 0 < K)
    (x : X) (y v : Y) (g : M → ℝ) (hg : UnitLip g) (t : ℝ) :
    orbitDifference ψ g (H.stable (x,y)) (H.stable (x,v)) t t ≤
      (4+K)*exp (c*(K+H.K))*exp (-c*t) := by
  rw [mul_assoc,← exp_add]
  have ha := (abs_le.mp (H.bounds (x,v)).1).1
  by_cases ht : K ≤ t + H.A (x,v)
  · let f := fun s => |g (ψ.act (s+t) (H.stable (x,y))) -
      g (ψ.act (s+t) (H.stable (x,v)))|^2
    have hm (w : Y) : Measurable fun s => g (ψ.act (s+t) (H.stable (x,w))) :=
      (hg.control.continuous one_pos).measurable.comp (ψ.measurable.comp
        ((measurable_id.add measurable_const).prodMk measurable_const))
    have hi : IntegrableOn f (Ico (-1:ℝ) 1) := by
      refine (integrableOn_const (C := (4:ℝ)) measure_Ico_lt_top.ne).mono'
        ((continuous_abs.measurable.comp ((hm y).sub (hm v))).pow_const 2).aestronglyMeasurable ?_
      apply Filter.Eventually.of_forall
      intro s
      have hb (p : M) : |g p| ≤ 1 := by simpa using hg.control.bound p
      rw [Real.norm_of_nonneg (show 0 ≤ f s from sq_nonneg _)]
      exact (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
        (add_le_add (hb _) (hb _))) 2).trans (by norm_num)
    refine le_trans (setIntegral_mono_set hi (ae_of_all _ (fun _ => sq_nonneg _))
      (ae_of_all _ (Ico_subset_Ico_left (by norm_num : (-1:ℝ) ≤ 0)))) ?_
    have he := h x y v g hg _ ht
    have h₁ (s : ℝ) : ψ.act (t+H.A (x,v)+s-H.s x y v) (D.point (x,y)) =
        ψ.act (s+t) (H.stable (x,y)) := by
      rw [Alignment.stable,← ψ.add]
      unfold Alignment.A
      congr 1
      linarith only [H.stable_add x H.y₀ y v]
    have h₂ (s : ℝ) : ψ.act (t+H.A (x,v)+s) (D.point (x,v)) =
        ψ.act (s+t) (H.stable (x,v)) := by
      rw [Alignment.stable,← ψ.add]
      congr 1
      ring
    simp_rw [h₁,h₂,abs_sub_comm (g (ψ.act _ (H.stable (x,v))))] at he
    refine he.trans (mul_le_mul (by linarith) ?_ (exp_pos _).le (by positivity))
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left ha hc.le])
  have he : 1 ≤ exp (c*(K+H.K)+ -c*t) := one_le_exp_iff.mpr (by
    have h' : 0 ≤ K+H.K-t := by linarith only [ht,ha]
    linarith only [mul_nonneg hc.le h'])
  exact (YoungStructure.difference_bound hg _ _ _).trans
    ((le_add_of_nonneg_right hk.le).trans (le_mul_of_one_le_right (by positivity) he))

end Flows.Framework
