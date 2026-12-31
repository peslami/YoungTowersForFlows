module

public import ErgodicTheory.Spectral.TimeKoopman

/-! # Uniform time means of squared correlations

The complex eigenfunction condition excludes invariant lines on the
centered subspace. Apply the uniform estimate there to real observables
and take the supremum over the initial ball. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace Flows.Framework.TimeMeans
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {ψ : BorelFlow X} {hp : ∀ t, MeasurePreserving (ψ.act t) μ μ}
local notation "H" => Lp ℂ 2 μ
local notation "L" => Lp ℝ 2 μ

/-- Embedding real observables. -/
def liftReal (f : Lp ℝ 2 μ) : H := Complex.ofRealCLM.compLp f

omit [IsFiniteMeasure μ] in
/-- Real representatives in the complex space. -/
theorem liftReal_eq (f : Lp ℝ 2 μ) : ⇑(liftReal f) =ᵐ[μ] fun x => (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp f

omit [IsFiniteMeasure μ] in
/-- Norm bound for the embedding. -/
theorem liftReal_le (f : Lp ℝ 2 μ) : ‖liftReal f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [liftReal_eq f] with y hy
  rw [hy,Complex.norm_real]

omit [IsFiniteMeasure μ] in
/-- Real correlation as a complex inner product. -/
theorem real_inner (hp : ∀ t, MeasurePreserving (ψ.act t) μ μ) {f g : X → ℝ} {u v : H}
    (hu : ⇑u =ᵐ[μ] fun x => (f x : ℂ)) (hv : ⇑v =ᵐ[μ] fun x => (g x : ℂ)) (t : ℝ) :
    ⟪u,pull hp t v⟫_ℂ = ((∫ x, f x * g (ψ.act t x) ∂μ : ℝ) : ℂ) := by
  rw [inner_flow,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hu,(hp t).quasiMeasurePreserving.ae hv] with y h h'
  simp [h,h']

/-- Centered constants vanish.
This works for every finite measure, including the zero measure. -/
theorem centered_constant (F : centered μ) {c : ℂ} (h : ∀ᵐ x ∂μ, F.val x = c) : F = 0 := by
  have hv : F.val = c • Lp.const 2 μ (1 : ℂ) := by
    apply Lp.ext
    filter_upwards [h, Lp.coeFn_smul c (Lp.const 2 μ (1 : ℂ)),
      Lp.coeFn_const 2 μ (1 : ℂ)] with x hx hs ho
    rw [hx, hs, Pi.smul_apply, ho]
    simp
  apply Subtype.ext
  change F.val = 0
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  calc
    ⟪F.val,F.val⟫_ℂ = ⟪c • Lp.const 2 μ (1 : ℂ), F.val⟫_ℂ := by rw [← hv]
    _ = 0 := by
      have hz : ⟪Lp.const 2 μ (1 : ℂ), F.val⟫_ℂ = 0 := F.property
      rw [inner_smul_left,hz,mul_zero]

/-- Rotation in the flow convention.
Put the frequency and time in the order used by the flow. -/
theorem phase_eigen (b t : ℝ) : phase b t = Complex.exp (↑(b*t)*Complex.I) := by
  rw [phase,Complex.ofReal_mul,← mul_assoc,mul_comm (t:ℂ)]

/-- Exclusion of invariant lines.
On a nonzero invariant line, strong continuity gives one real frequency. -/
theorem noLine (hc : ContinuousAction hp) (he : ψ.EigenConstants μ hp) :
    NoLine (action hp hc) := by
  intro F h
  by_contra hF
  obtain ⟨b,hb⟩ := line (a := action hp hc) hF h
  obtain ⟨c,hc'⟩ := he b F.val (fun t => by
    rw [← phase_eigen]
    exact congrArg Subtype.val (hb t))
  exact hF (centered_constant F hc')

/-- Average of real squared correlations.
Lebesgue measure on the time interval is divided by the interval length. -/
def lateAverage (ψ : BorelFlow X) (T : ℝ) (f g : L) : ℝ :=
  T⁻¹ * ∫ t in T..2*T, |∫ x, f x * g (ψ.act t x) ∂μ| ^ 2

omit [IsFiniteMeasure μ] in
/-- Real to complex correlations. -/
theorem lateAverage_eq (hp : ∀ t, MeasurePreserving (ψ.act t) μ μ) (T : ℝ) (f g : L) :
    lateAverage ψ T f g = squared ψ T (liftReal f) (liftReal g) := by
  unfold lateAverage squared
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← inner_flow hp t (liftReal f) (liftReal g),real_inner hp (liftReal_eq f) (liftReal_eq g),
    Complex.norm_real,Real.norm_eq_abs]

/-- Uniform bound on the initial ball.
The final observable is fixed before choosing the threshold in time. -/
theorem initialBall (hc : ContinuousAction hp) (he : ψ.EigenConstants μ hp)
    (g : L) (hg : (∫ x, g x ∂μ) = 0) (M : ℝ) :
    ∀ ε > (0:ℝ), ∀ᶠ T in atTop, ∀ f : L, ‖f‖ ≤ M → |lateAverage ψ T f g| < ε := by
  have h₀ : (∫ x, liftReal g x ∂μ) = 0 := by
    rw [integral_congr_ae (liftReal_eq g),integral_complex_ofReal,hg,Complex.ofReal_zero]
  intro ε hε
  filter_upwards [late hp hc (noLine hc he) _ h₀ M ε hε] with T hr
  intro f hf
  rw [lateAverage_eq hp]
  exact hr _ ((liftReal_le f).trans hf)

/-- Lemma 7.3 (Time means of squared correlations).
The hypothesis on complex eigenfunctions includes invariant functions.
The supremum for a negative radius is the real supremum of the empty set. -/
theorem timeMean (hc : ContinuousAction hp) (he : ψ.EigenConstants μ hp)
    (g : L) (hg : (∫ x, g x ∂μ) = 0) (M : ℝ) :
    Tendsto (fun R => sSup {z : ℝ | ∃ f : L, ‖f‖ ≤ M ∧ z = lateAverage ψ R f g})
      atTop (𝓝 0) := by
  by_cases hM : 0 ≤ M
  swap
  · have hempty (R : ℝ) : {z : ℝ | ∃ f : L, ‖f‖ ≤ M ∧ z = lateAverage ψ R f g} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨f,hf,_⟩
      exact hM ((norm_nonneg f).trans hf)
    simp_rw [hempty, Real.sSup_empty]
    exact tendsto_const_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [initialBall hc he g hg M (ε/2) (by positivity)] with R hR
  let S := {z : ℝ | ∃ f : L, ‖f‖ ≤ M ∧ z = lateAverage ψ R f g}
  have hs : lateAverage ψ R 0 g ∈ S := ⟨0,by simpa using hM,rfl⟩
  have hu : ε/2 ∈ upperBounds S := by
    rintro z ⟨f,hf,rfl⟩
    exact (abs_lt.mp (hR f hf)).2.le
  rw [Real.dist_eq,sub_zero,abs_lt]
  have hl := (abs_lt.mp (hR 0 (by simpa using hM))).1
  exact ⟨lt_of_lt_of_le (by linarith : -ε < lateAverage ψ R 0 g)
    (le_csSup ⟨_,hu⟩ hs),lt_of_le_of_lt (csSup_le ⟨_,hs⟩ hu) (by linarith)⟩

omit [IsFiniteMeasure μ] in
/-- Complexification of strong continuity.
This lets the real continuity hypothesis be used directly. -/
theorem continuous_of_real
    (hc : ∀ f : L, Continuous fun t => Lp.compMeasurePreserving _ (hp t) f) :
    ContinuousAction hp := by
  intro F
  let u := Complex.reCLM.compLp F
  let v := Complex.imCLM.compLp F
  have eq : F = liftReal u + Complex.I • liftReal v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (liftReal u) (Complex.I • liftReal v),
      Lp.coeFn_smul Complex.I (liftReal v),liftReal_eq u,liftReal_eq v,
      Complex.reCLM.coeFn_compLp F,Complex.imCLM.coeFn_compLp F] with x hx hs hr hi hu hv
    rw [hx, Pi.add_apply, hs, Pi.smul_apply, hr, hi]
    unfold u v
    rw [hu,hv,Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul,mul_comm Complex.I,
      Complex.re_add_im]
  have lift (f : L) : Continuous fun t => pull hp t (liftReal f) := by
    refine ((Complex.ofRealCLM.compLpL 2 μ).continuous.comp (hc f)).congr ?_
    intro t
    apply Lp.ext
    filter_upwards [pull_eq hp t (liftReal f),
      (hp t).quasiMeasurePreserving.ae (liftReal_eq f),
      liftReal_eq (Lp.compMeasurePreserving _ (hp t) f),
      Lp.coeFn_compMeasurePreserving f (hp t)] with x h₁ h₂ h₃ h₄
    exact h₃.trans ((congrArg Complex.ofReal h₄).trans (h₁.trans h₂).symm)
  conv =>
    arg 1
    ext t
    rw [eq, map_add, map_smul]
  exact (lift u).add ((lift v).const_smul Complex.I)

end Flows.Framework.TimeMeans
end
