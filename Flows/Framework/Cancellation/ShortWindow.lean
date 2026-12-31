module

public import Flows.Framework.Cancellation.ShortPairing
public import Flows.Framework.Cancellation.ShortReady

/-! # Window estimates for the change of stable origin -/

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
variable {r A : ℝ}

/-- Square of the conditional integral.
Average in the second past at fixed future and then use the
joint measure to integrate the conditional square. -/
theorem conditional_square {F : X × (ℕ → ι) → ℝ} (hm : Measurable F)
    (hi : Integrable (fun p => F p ^ 2) V.E.m) :
    let f := fun x => ∫ z, F (x,z) ∂V.E.K x
    Integrable (fun x => f x ^ 2) T.ν ∧
      (∫ x, f x ^ 2 ∂T.ν) ≤ ∫ p, F p ^ 2 ∂V.E.m := by
  intro f
  let _ : IsFiniteMeasure T.ν := ⟨T.mass.trans_lt ENNReal.one_lt_top⟩
  let _ : ProbabilityTheory.IsMarkovKernel V.E.K := ⟨fun x => ⟨V.E.normalized x⟩⟩
  have hf : Measurable f := (V.measurable_stableMean (U := fun p _ => F p)
    (hm.comp measurable_fst)).comp (measurable_id.prodMk (measurable_const (a := 0)))
  rw [V.E.disintegration] at hi ⊢
  obtain ⟨hs,ht⟩ := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi
  simp only [Real.norm_of_nonneg (sq_nonneg _)] at ht
  have hu := hs.mono fun x hx => height_mean_square (V.E.normalized x) (fun z => F (x,z)) hx
  have hj := ht.mono_nonneg (hf.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) hu
  exact ⟨hj,(integral_mono_ae hj ht hu).trans_eq (Measure.integral_compProd hi).symm⟩

/-- Window estimate with a smaller rate.
For negative starting times use the uniform bound on each
unit interval. This permits matching the rate to the roof moment. -/
theorem window_rate (ht : T.ExponentialTail) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ a : ℝ, 0 < a → a ≤ c →
      ∀ g, UnitLip g → ∀ y t b n, Integrable (V.windowError g y t b n) V.E.m ∧
      (∫ p, V.windowError g y t b n p ∂V.E.m) ≤ n*D*Real.exp (-a*(t+b)) := by
  obtain ⟨c,D,hc,hD,he⟩ := V.unit_error_decay ht
  refine ⟨c,4+D,hc,by positivity,?_⟩
  intro a ha ha' g hg y t b n
  induction n with
  | zero =>
    have hz : V.windowError g y t b 0 = 0 := by funext p; simp [windowError]
    simp [hz]
  | succ n ih =>
    rw [V.window_succ hg y t b n]
    obtain ⟨hi,hu⟩ := V.unit_error_bound hg y (t+(b+n))
    refine ⟨ih.1.add hi,?_⟩
    simp only [Pi.add_apply]
    rw [integral_add ih.1 hi,Nat.cast_succ,add_mul,one_mul,add_mul]
    refine add_le_add ih.2 ?_
    rcases le_total (t+b) 0 with h|h
    · exact hu.trans ((show 4 ≤ 4+D by linarith).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos
          (neg_nonpos.mpr ha.le) h))))
    refine (he g hg y _).trans (mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity))
    linarith [mul_le_mul_of_nonneg_right ha' h,show 0 ≤ c*n by positivity]

/-- Support at fixed first past.
Center the interval using one reference future. The variation
of the preceding time enlarges the support by at most twice
the geometric constant, independently of the return count. -/
theorem short_window_support (hv : EntryEstimates T v γ C r)
    {N : ℕ} (hN : 2*(C+2*T.C) ≤ (N:ℝ)) (n : ℕ) (x₀ x : X) (y : ℕ → ι) :
    let b := -(C+2*T.C) - preceding (T := T) n (x₀,y)
    ∀ s, s ∉ Ico b (b+N) →
      v ((backward T.B)^[n] (x,y)).1 (s + preceding (T := T) n (x,y)) = 0 := by
  intro b s hs
  apply hv.support
  have hg := T.distortion.exponent
  have hu := Real.rpow_le_one (dist_nonneg (x := x) (y := x₀)) (T.distortion.diameter x x₀) hg.le
  have hd := (preceding_holder (T := T) hg le_rfl n x x₀ y).trans
    ((mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*T.C by linarith [T.constant])).trans_eq (mul_one _))
  by_contra! h
  apply hs
  unfold b
  constructor <;> linarith [abs_lt.mp h,abs_le.mp hd]

/-- Pairing on a bounded height window.
At fixed first past use Cauchy–Schwarz in height. Integrate
over the second past against the conditional measure at each
future, then integrate over futures. -/
theorem short_section (hv : EntryEstimates T v γ C r) (hg : UnitLip g)
    {N : ℕ} (hN : 2*(C+2*T.C) ≤ (N:ℝ)) (n : ℕ) (x₀ : X) (y : ℕ → ι) (t : ℝ) :
    let b := -(C+2*T.C) - preceding (T := T) n (x₀,y)
    let W := V.windowError g (V.π y) t b N
    let D := fun x => ∫ z, ∫ s, V.shortGap v n t g (x,y) z s ∂volume ∂V.E.K x
    Integrable W V.E.m → Integrable (fun x => D x ^ 2) T.ν ∧
      (∫ x, D x ^ 2 ∂T.ν) ≤ C^2 * ∫ p, W p ∂V.E.m := by
  intro b W D hi
  let _ := T.phase_borel
  let F := fun p : X × (ℕ → ι) => ∫ s, V.shortGap v n t g (p.1,y) p.2 s
  have hm : Measurable F := by
    have hf : Measurable (fun z : (X × (ℕ → ι)) × ℝ => V.shortGap v n t g (z.1.1,y) z.1.2 z.2) := by
      have he (w : (ℕ → ι) → Y) (hw : Measurable w) :
          Measurable (fun z : (X × (ℕ → ι)) × ℝ =>
            g (ψ.act (t+z.2) (T.b (z.1.1,w z.1.2)))) :=
        (hg.control.continuous zero_lt_one).measurable.comp (ψ.measurable.comp
          ((measurable_const.add measurable_snd).prodMk (T.stable_origin.comp
            (measurable_fst.fst.prodMk (hw.comp measurable_fst.snd)))))
      exact ((hv.measurable.comp (V.return_projection n).measurable).comp
        ((measurable_fst.fst.prodMk (measurable_const (a := y))).prodMk measurable_snd)).mul
          ((he _ (measurable_const (a := V.π y))).sub (he _ V.measurable))
    exact hf.stronglyMeasurable.integral_prod_right'.measurable
  have he (p : X × (ℕ → ι)) : F p ^ 2 ≤ C^2 * W p := by
    let f := fun s => v ((backward T.B)^[n] (p.1,y)).1
      (s + preceding (T := T) n (p.1,y))
    have hb : HeightBound f C := (hv.height ((backward T.B)^[n] (p.1,y)).1).translated
      (a := -preceding (T := T) n (p.1,y)) (Eventually.of_forall fun s => by simp [f])
    have hf : Measurable f := (hv.regular.1 _).continuous.measurable.comp
      (measurable_id.add measurable_const)
    obtain ⟨hh,hj⟩ := V.test_square hg (V.π y) t p b (b+N)
    exact height_window_pair hf hb (short_window_support hv hN n x₀ p.1 y) hh hj
  have hj := (hi.const_mul (C^2)).mono_nonneg (hm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall he)
  obtain ⟨ha,hb⟩ := V.conditional_square hm hj
  refine ⟨ha,hb.trans ((integral_mono hj (hi.const_mul _) he).trans_eq ?_)⟩
  rw [integral_const_mul]

end
end Flows.Framework.YoungStructure.Realization
