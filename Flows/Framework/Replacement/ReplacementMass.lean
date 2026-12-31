module

public import Flows.Framework.Recovery.StableRecovery

/-! # Mass and integrated size in the replacement estimate -/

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

/-- Height norm after changing origins.
Lebesgue translation invariance removes the dependence of the
height norm on the past. Integrate using the future marginal. -/
theorem stable_size (hm : Measurable (uncurry v)) :
    (∫ p, heightSize (V.atUnstable v p) ∂V.E.m) = ∫ x, heightSize (v x) ∂T.ν := by
  have hp : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  have he := integral_map_of_stronglyMeasurable (μ := V.E.m) hp.measurable
    (measurable_heightSize hm).stronglyMeasurable
  rw [hp.map_eq] at he
  refine Eq.trans (integral_congr_ae ?_) he.symm
  refine Eventually.of_forall fun p => ?_
  simp only [atUnstable,heightSize]
  rw [integral_sub_right_eq_self (fun s => v p.1 s ^ 2)]

/-- From the product norm to integrated smallness.
Use the normalized future measure to pass from the square
integral over future and height to the mean of the height norms. -/
theorem stable_size_bound (hm : Measurable (uncurry v)) (hk : 0 ≤ K)
    (hi : Integrable (fun p => uncurry v p ^ 2) (T.ν.prod volume))
    (hb : (∫ p, uncurry v p ^ 2 ∂T.ν.prod volume) ≤ K^2) :
    (∫ p, heightSize (V.atUnstable v p) ∂V.E.m) ≤ K := by
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  have he : (fun x => heightSize (v x)^2) = fun x => ∫ s, uncurry v (x,s)^2 := by
    funext x
    exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hj : Integrable (fun x => heightSize (v x)^2) T.ν := he.symm ▸ hi.integral_prod_left
  have h := height_mean_square T.mass _ hj
  rw [he,← integral_prod _ hi] at h
  rw [V.stable_size hm]
  nlinarith [h.trans hb]

/-- Vanishing mass.
The constant test is independent of time. Apply the replacement
estimate at the delay plus successive integer times. -/
theorem stable_mass_zero (hw : w.Reference) (hc : 0 < c) (j : ℕ)
    (he : ∀ g, UnitLip g → ∀ t : ℝ, D ≤ t →
      |u.centered w ψ T.u T.ν Q j t g - V.stableObservation v (t-D) g| ≤
        C*Real.exp (C*q-c*(t-D))) (s : ℝ) :
    V.stableObservation v s (fun _ => 1) = 0 := by
  have hg : UnitLip (fun _ : M => (1 : ℝ)) :=
    ⟨1,0,by norm_num,le_rfl,by norm_num,by simp,by simp⟩
  have hb (n : ℕ) : |V.stableObservation v s (fun _ => 1)| ≤
      C*Real.exp (C*q)*Real.exp (-c)^n := by
    have h := he _ hg (D+n) (le_add_of_nonneg_right (by positivity))
    rw [u.centered_one w ψ T.u (hw.mass T.mass),zero_sub,abs_neg,add_sub_cancel_left,
      sub_eq_add_neg,Real.exp_add,← mul_assoc,← neg_mul,mul_comm (-c),Real.exp_nat_mul] at h
    exact h
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-c)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))).const_mul (C*Real.exp (C*q))
  rw [mul_zero] at ht
  exact abs_nonpos_iff.mp (ge_of_tendsto' ht hb)

end
end Flows.Framework.YoungStructure.Realization
