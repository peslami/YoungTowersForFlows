import Flows.Billiards3D.Towers.JoinCocycle
import Flows.Billiards3D.Towers.JoinShiftIntegral
import Flows.Billiards3D.Rectangles.LateTests

/-! # The stable estimate from Q8 -/

open Set Billiard3D Real MeasureTheory
noncomputable section
namespace Flows.Billiards3D.Section.Block

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {A : Block S} {γ L c K t : ℝ}

/-- Restriction to the unit interval. -/
theorem unit_part {f : ℝ → ℝ} (hm : Measurable f) (hp : ∀ s, 0 ≤ f s) (hb : ∀ s, f s ≤ 4) :
    (∫ s in (0:ℝ)..1, f s) ≤ (∫ s in (-1:ℝ)..1, f s) ∧
    (∫ s in (0:ℝ)..1, f s) ≤ 4 := by
  have hi (r : ℝ) : IntegrableOn (fun _ => (4:ℝ)) (Ioc r 1) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hf (r : ℝ) : IntegrableOn f (Ioc r 1) :=
    (hi r).mono' hm.aestronglyMeasurable (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hp s)]; exact hb s)
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  constructor
  · exact setIntegral_mono_set (hf _) (ae_of_all _ hp)
      (ae_of_all _ fun _ h => ⟨lt_trans (by norm_num : (-1:ℝ) < 0) h.1,h.2⟩)
  refine (integral_mono (hf _) (hi _) hb).trans_eq ?_
  rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const]
  norm_num

/-- Stable origins with a fixed reference past.
The time for Q8 includes the shift at the second past. -/
theorem stable_section {ψ : Framework.BorelFlow M} (h₂ : A.Q2 γ L) (h₈ : A.Q8 ψ c K) (hc : 0 < c) (hK : 0 < K)
    (x : A.I) (u y v : A.J) (t : ℝ) (g : M → ℝ) (hg : Framework.HolderControl g 1 1) :
    (∫ s in (0:ℝ)..1, |g (ψ.act (t+s+A.a x u y) (A.point (x,y))) -
      g (ψ.act (t+s+A.a x u v) (A.point (x,v)))|^2) ≤
      (4+K)*exp (c*(2*K))*exp (-c*t) := by
  let f := fun s => |g (ψ.act (t+s+A.a x u y) (A.point (x,y))) -
      g (ψ.act (t+s+A.a x u v) (A.point (x,v)))|^2
  have hm (w : A.J) : Measurable (fun s => g (ψ.act (t+s+A.a x u w) (A.point (x,w)))) :=
    (hg.continuous zero_lt_one).measurable.comp (ψ.measurable.comp
      (((measurable_const.add measurable_id).add measurable_const).prodMk measurable_const))
  have hh := unit_part (f := f) ((continuous_abs.measurable.comp ((hm y).sub (hm v))).pow_const 2)
    (fun _ => sq_nonneg _) (fun _ => (PairRates.oscillation hg _ _).1)
  change (∫ s in (0:ℝ)..1, f s) ≤ _
  rw [mul_assoc,← exp_add]
  have ha := abs_le.mp (h₈ x u v).1
  by_cases ht : K*1 ≤ t + A.a x u v
  · have h := (h₈ x y v).2 g hg 1 (t+A.a x u v) le_rfl ht
    have he (s : ℝ) : t+A.a x u v+s-A.a x y v = t+s+A.a x u y := by
      linarith only [a_sub h₂ x u y v]
    have he' (s : ℝ) : t+A.a x u v+s = t+s+A.a x u v := by ring
    simp_rw [he,he',abs_sub_comm (g (ψ.act _ (A.point (x,v))))] at h
    refine hh.1.trans (h.trans (mul_le_mul (by linarith : K ≤ 4+K) ?_
      (exp_pos _).le (by positivity)))
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left ha.1 hc.le])
  have he : 1 ≤ exp (c*(2*K)+ -c*t) := one_le_exp_iff.mpr (by
    have h : 0 ≤ 2*K-t := by linarith only [ht,ha.1]
    linarith only [mul_nonneg hc.le h])
  exact hh.2.trans ((le_add_of_nonneg_right hK.le).trans
    (le_mul_of_one_le_right (by positivity) he))

end Flows.Billiards3D.Section.Block
