module

public import Flows.Framework.Plaques.DelayTail

/-! # Integrating the delayed levels at fixed symbolic past -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
namespace Realization
open Past Tower
variable (V : T.Realization)
open scoped ENNReal
noncomputable section
local notation "Z" => (X × (ℕ → ι)) × ℝ
open NaturalExtension
variable {f : M → ℝ} {K α L A : ℝ}
local notation "B" => ℕ × (ℕ → ι)
variable {g : M → ℝ}

/-- Height integrability. At fixed future and past,
both observations are bounded on the finite preceding interval. -/
theorem height_product (h : V.UnstableRegular f K α) (hg : Measurable g)
    (hb : ∀ p, |g p| ≤ L) (x : X) (y : ℕ → ι) (t : ℝ) :
    IntegrableOn (fun v => f (ψ.act v (T.u (x,V.π y))) *
      g (ψ.act (t+v) (T.u (x,V.π y)))) (Ico (-V.previousTime y) 0) := by
  have ha : Measurable (fun v : ℝ => t+v) := measurable_const.add measurable_id
  have hm := (V.level_slice h.measurable y x).mul
    ((V.level_slice hg y x).comp ha)
  refine (integrableOn_const (C := K*|L|) (by simp [Real.volume_Ico])).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (h.bound _) ((hb _).trans (le_abs_self _)) (abs_nonneg _)
    ((abs_nonneg _).trans (h.bound (T.u (x,V.π y))))

/-- Series at fixed past.
There are only finitely many contributing delays at the fixed past.
Integrate over the normalized future measure before summing. -/
theorem level_series (h : V.UnstableRegular f K α) (hk : 0 < K)
    (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) (y : ℕ → ι) (t : ℝ) :
    HasSum (fun i : ℕ => (V.levelFamily h hk).delayed ψ T.u T.ν t g (i,y))
      (∫ x, V.E.H x y * (∫ v in Ico (-V.previousTime y) 0,
        f (ψ.act v (T.u (x,V.π y))) * g (ψ.act (t+v) (T.u (x,V.π y)))) ∂T.ν) := by
  let F (i : ℕ) (x : X) := ∫ s, V.levelValue f i y x s *
    g (ψ.act (t-i+s) (T.u (x,V.π y)))
  have hi (i : ℕ) : Integrable (F i) T.ν := by
    let u := (V.levelFamily h hk).profile (i,y)
    obtain ⟨R,P,hr,hp,hs,hu⟩ := u.bounded
    exact (u.observation_bound ψ T.unstable_origin T.mass (t-i) hg hb hp hr hs hu).1
  have hs : Summable fun i => ∫ x, ‖F i x‖ ∂T.ν := by
    apply summable_of_ne_finset_zero (s := Finset.range ⌈V.previousTime y⌉₊)
    intro i hi
    have he := Nat.ceil_le.mp (le_of_not_gt (mt Finset.mem_range.mpr hi))
    simp [F,V.inactive_value f i y he]
  have he (x : X) := (V.sum_levels x y t (V.height_product h hg hb x y t)).tsum_eq
  have ht := hasSum_integral_of_summable_integral_norm hi hs
  unfold F at ht
  simp_rw [he] at ht
  exact ht

end
end Realization
end YoungStructure
end Flows.Framework
