module

public import Flows.Framework.Cancellation.RelevantWindow

/-! # Variation at fixed past after the initial returns -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework

/-- Unequal height origins.
Use the positive increment in the direction of the larger
height and reverse the sign when necessary. -/
theorem TranslateBounds.origins {f : ℝ → ℝ} {K L : ℝ} (hf : TranslateBounds f K L)
    (a b : ℝ) : HeightBound (fun s => f (s-a) - f (s-b)) (|a-b| * L) := by
  rcases lt_trichotomy a b with he|he|he
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr he)]
    have h := hf.2 (b-a) (by linarith)
    have hw := h.scale (a := -1) (L := (b-a)*L) (by simp)
    apply hw.translated (a := b)
    exact Eventually.of_forall fun s => by rw [show s-b+(b-a) = s-a by ring]; ring
  · subst b
    simp [HeightBound]
  rw [abs_of_pos (sub_pos.mpr he)]
  apply (hf.2 (a-b) (by linarith)).translated (a := a)
  exact Eventually.of_forall fun s => by rw [show s-a+(a-b) = s-b by ring]

end Flows.Framework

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

/-- Initial variation in unstable coordinates.
At fixed past separate the variation of the stable profile
from the change of the height origin. -/
theorem entry_origin_variation (hv : EntryEstimates T v γ C a)
    (hc : 0 ≤ C) (ha : 0 < a) (hg : 0 < γ) (hz : γ ≤ T.ζ)
    (x z : X) (y : ℕ → ι) :
    HeightBound (fun s => V.atUnstable v (x,y) s - V.atUnstable v (z,y) s)
      (2*(1+T.C)*(C/a)*dist x z ^ γ) := by
  let b := T.B.shift x (V.π y)
  let d := T.B.shift z (V.π y)
  have hb : HeightBound (fun s => v x (s-b) - v z (s-b)) (C/a * dist x z ^ γ) :=
    (hv.regular.2.2 x z).translated (a := b) (Eventually.of_forall fun _ => rfl)
  have hd := (TranslateBounds.of_derivative (hv.height z)
    (hv.regular.1 z) (hv.regular.2.1 z)).origins b d
  have hm (p : X) (t : ℝ) : Measurable (fun s => v p (s-t)) :=
    (hv.regular.1 p).continuous.measurable.comp (measurable_id.sub measurable_const)
  have ht := T.constant
  have he : |b-d| ≤ T.C * dist x z ^ γ :=
    (T.regular x z (V.π y)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge_of_imp dist_nonneg (T.distortion.diameter x z)
        hz (fun _ h => by linarith)) (by linarith))
  have hw := hb.add_bound hd ((hm x b).sub (hm z b)) ((hm z b).sub (hm z d))
    (A := 2*(1+T.C)*(C/a)*dist x z ^ γ)
    (by linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ C/a by positivity)])
  simpa only [sub_add_sub_cancel,atUnstable,b,d] using hw

/-- Backward iterates with common past.
The past coordinates agree at every depth, and each inverse
branch contracts the distance between the two futures. -/
theorem backward_pair (n : ℕ) (x z : X) (y : ℕ → ι) :
    ((backward T.B)^[n] (x,y)).2 = ((backward T.B)^[n] (z,y)).2 ∧
    dist ((backward T.B)^[n] (x,y)).1 ((backward T.B)^[n] (z,y)).1 ≤ T.lam ^ n * dist x z := by
  induction n generalizing x z y with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply,backward]
    obtain ⟨he,hb⟩ := ih (T.B.inverse (y 0) x) (T.B.inverse (y 0) z) (tail y)
    refine ⟨he,hb.trans ?_⟩
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (T.distortion.contracts _ _ _) (pow_nonneg T.distortion.factor.le _)

/-- Variation after the initial block.
The elapsed time depends only on the past, so the two
initial profiles undergo the same translation. -/
theorem initial_variation (hv : EntryEstimates T v γ C a)
    (hc : 0 ≤ C) (ha : 0 < a) (hg : 0 < γ) (hz : γ ≤ T.ζ)
    (n : ℕ) (x z : X) (y : ℕ → ι) :
    HeightBound (fun s => V.entryIterate B v n 0 (x,y) s - V.entryIterate B v n 0 (z,y) s)
      (2*(1+T.C)*(C/a)*(T.lam ^ n) ^ γ) := by
  let p := (backward T.B)^[n] (x,y)
  let q := (backward T.B)^[n] (z,y)
  obtain ⟨he,hd⟩ := backward_pair (T := T) n x z y
  have ht : p.2 = q.2 := he
  have hk : 0 ≤ T.C := zero_le_one.trans T.constant
  have hh : dist p.1 q.1 ≤ T.lam ^ n := hd.trans
    (mul_le_of_le_one_right (pow_nonneg T.distortion.factor.le _) (T.distortion.diameter x z))
  have hb := (V.entry_origin_variation hv hc ha hg hz p.1 q.1 p.2).mono
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hh hg.le)
      (show 0 ≤ 2*(1+T.C)*(C/a) by positivity))
  apply hb.translated (a := -elapsed tail V.previousTime n y)
  refine Eventually.of_forall fun s => ?_
  rw [sub_neg_eq_add,show (q.1,p.2) = q by rw [ht]]
  rfl

/-- Variation of the normalized difference.
Take the translate difference of the difference between
the two initial profiles, then multiply by the normalizing factor. -/
theorem initial_difference (hv : EntryEstimates T v γ C a)
    (hc : 0 ≤ C) (ha : 0 < a) (hg : 0 < γ) (hz : γ ≤ T.ζ)
    (n : ℕ) (x z : X) (y : ℕ → ι) (η : ℝ) {t : ℝ} (ht : 0 < t) :
    HeightBound (fun s => V.entryDifference B v n 0 η t (x,y) s -
      V.entryDifference B v n 0 η t (z,y) s)
      (t ^ (-η) * (2 * (2*(1+T.C)*(C/a)*(T.lam ^ n) ^ γ))) := by
  have hm : Measurable (uncurry (V.entryIterate B v n 0)) :=
    V.measurable_transport (V.measurable_atUnstable hv.measurable) n
  have hs (p : X) : Measurable (V.entryIterate B v n 0 (p,y)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hd := (V.initial_variation (B := B) hv hc ha hg hz n x z y).shift_sub
    ((hs x).sub (hs z)) (-t)
  have hw := hd.scale (a := t ^ (-η)) (L := t ^ (-η) * (2 * (2*(1+T.C)*(C/a)*(T.lam ^ n) ^ γ)))
    (by rw [abs_of_pos (Real.rpow_pos_of_pos ht _)])
  apply hw.translated (a := 0)
  refine Eventually.of_forall fun s => ?_
  unfold entryDifference
  rw [sub_zero,sub_neg_eq_add]
  ring

end
end Flows.Framework.YoungStructure.Realization
