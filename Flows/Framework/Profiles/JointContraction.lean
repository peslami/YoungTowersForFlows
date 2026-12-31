module

public import Flows.Framework.Profiles.EntryObservation
public import Flows.Framework.Profiles.AveragedContraction

/-! # Stable contraction on the joint measure -/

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

/-- Integrating a uniform future estimate.
Compare the joint density with its upper bound before integrating
over the normalized past marginal. -/
theorem joint_upper {H : X × (ℕ → ι) → ℝ} (hi : Integrable H V.E.m)
    (hp : ∀ p, 0 ≤ H p) (hl : 0 ≤ L) (hh : ∀ x y, 0 ≤ V.E.H x y ∧ V.E.H x y ≤ L)
    (hb : ∀ y, Integrable (fun x => H (x,y)) T.ν ∧ (∫ x, H (x,y) ∂T.ν) ≤ K) :
    (∫ p, H p ∂V.E.m) ≤ L*K := by
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  have h (x y) := mul_nonneg (hh x y).1 (hp (x,y))
  rw [V.integrate_joint hi]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun y => integral_nonneg fun x => h x y)
    (integrable_const (L*K)) (Eventually.of_forall fun y => ?_)).trans_eq ?_
  · refine (integral_mono_of_nonneg (Eventually.of_forall fun x => h x y)
      ((hb y).1.const_mul L) (Eventually.of_forall fun x =>
        mul_le_mul_of_nonneg_right (hh x y).2 (hp (x,y)))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb y).2 hl
  simp [integral_const,Measure.real,V.E.mass]

/-- Unit interval error.
Compare the fixed past and the projected symbolic past over a
unit interval beginning at the signed time t. -/
def unitError (g : M → ℝ) (y : Y) (t : ℝ) (p : X × (ℕ → ι)) :=
  orbitDifference ψ g (T.b (p.1,y)) (T.b (p.1,V.π p.2)) t t

/-- Uniform domination on a unit interval.
The squared difference is at most four even at negative times. -/
theorem unit_error_bound (hg : UnitLip g) (y : Y) (t : ℝ) :
    Integrable (V.unitError g y t) V.E.m ∧ (∫ p, V.unitError g y t p ∂V.E.m) ≤ 4 := by
  let _ := T.phase_borel
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have hm (w : X × (ℕ → ι) → Y) (hw : Measurable w) :
      Measurable (fun z : (X × (ℕ → ι)) × ℝ =>
        g (ψ.act (z.2+t) (T.b (z.1.1,w z.1)))) :=
    (hg.control.continuous zero_lt_one).measurable.comp (ψ.measurable.comp
      ((measurable_snd.add measurable_const).prodMk (T.stable_origin.comp
        ((measurable_fst.comp measurable_fst).prodMk (hw.comp measurable_fst)))))
  have he : StronglyMeasurable (V.unitError g y t) :=
    ((continuous_abs.measurable.comp ((hm (fun _ => y) measurable_const).sub
      (hm _ (V.measurable.comp measurable_snd)))).pow_const (2 : ℕ)).stronglyMeasurable.integral_prod_right'
  have hb (p) : V.unitError g y t p ≤ 4 := difference_bound hg _ _ _
  have hi : Integrable (V.unitError g y t) V.E.m := by
    refine (integrable_const (4 : ℝ)).mono' he.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have hp : 0 ≤ V.unitError g y t p := integral_nonneg fun _ => sq_nonneg _
    rw [Real.norm_of_nonneg hp]
    exact hb p
  exact ⟨hi,(integral_mono hi (integrable_const 4) hb).trans_eq (by
    simp [integral_const,Measure.real,← Measure.snd_univ,V.E.mass])⟩

/-- All signed starting times.
For nonnegative times use averaged contraction with the past
held fixed. For earlier times the exponential factor exceeds one. -/
theorem unit_error_decay (ht : T.ExponentialTail) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ g, UnitLip g → ∀ y t,
      (∫ p, V.unitError g y t p ∂V.E.m) ≤ D*Real.exp (-c*t) := by
  obtain ⟨c,D,hc,hD,he⟩ := T.averaged_contraction ht
  obtain ⟨L,hL,hl⟩ := V.E.bounds
  refine ⟨c,4+L*D,hc,by positivity,fun g hg y t => ?_⟩
  obtain ⟨hi,hb⟩ := V.unit_error_bound hg y t
  rcases le_total 0 t with hs|hs
  · refine (V.joint_upper hi (fun p => integral_nonneg fun _ => sq_nonneg _) hL.le
      (fun x z => ⟨(inv_pos.mpr hL).le.trans (hl x z).1,(hl x z).2⟩)
      (fun z => he g hg y (V.π z) t hs)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  exact hb.trans ((show (4:ℝ) ≤ 4+L*D by nlinarith).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc.le) hs))))

end
end Flows.Framework.YoungStructure.Realization
