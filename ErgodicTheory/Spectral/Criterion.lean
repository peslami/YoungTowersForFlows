module

public import ErgodicTheory.Spectral.TimeSquare
public import ErgodicTheory.Spectral.StrongContinuity

/-! # A spectral criterion for weak mixing of measurable flows

For a finite invariant measure, weak mixing is expressed by vanishing
means of squared correlations over the intervals from T to 2T. Only the
final observable must have integral zero. Testing an eigenfunction after
subtracting its constant part gives the converse to the uniform estimate.
-/

@[expose] public section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace Flows.Framework.TimeMeans

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {ψ : BorelFlow X} (hp : ∀ t, MeasurePreserving (ψ.act t) μ μ)
local notation "H" => Lp ℂ 2 μ

/-- Weak mixing in mean square.
The time interval has length T and both observables may be complex. -/
def WeakMixing (ψ : BorelFlow X) (μ : Measure X) [IsFiniteMeasure μ] : Prop :=
  ∀ f g : Lp ℂ 2 μ, (∫ x, g x ∂μ) = 0 → Tendsto (fun T => squared ψ T f g) atTop (𝓝 0)

omit [IsFiniteMeasure μ] in
/-- A rotating observable.
For an eigenfunction the integrand in its own squared correlation is constant. -/
theorem rotating_square {b : ℝ} {g : H} (hg : ∀ t, pull hp t g = phase b t • g)
    {T : ℝ} (hT : 0 < T) : squared ψ T g g = ‖⟪g,g⟫_ℂ‖ ^ 2 := by
  have h (t : ℝ) : ‖⟪g,pull hp t g⟫_ℂ‖ = ‖⟪g,g⟫_ℂ‖ := by
    rw [hg,inner_smul_right,norm_mul,phase_unit,one_mul]
  unfold squared
  simp_rw [← inner_flow hp,h]
  rw [intervalIntegral.integral_const,smul_eq_mul,show 2*T-T = T by ring,
    inv_mul_cancel_left₀ hT.ne']

/-- Removing the constant part.
The quotient of the two inner products projects onto the constants
for every finite measure. For the zero measure both products vanish. -/
theorem centered_rotation {b : ℝ} {f : H} (hf : ∀ t, pull hp t f = phase b t • f) :
    ∃ c : ℂ, let g := f - c • Lp.const 2 μ (1 : ℂ)
             g ∈ centered μ ∧ ∀ t, pull hp t g = phase b t • g := by
  let e := Lp.const 2 μ (1 : ℂ)
  let c := ⟪e,f⟫_ℂ / ⟪e,e⟫_ℂ
  refine ⟨c,?_,?_⟩
  · change ⟪e,f - c • e⟫_ℂ = 0
    rw [inner_sub_right,inner_smul_right]
    by_cases h : ⟪e,e⟫_ℂ = 0
    · have he := (inner_self_eq_zero (𝕜 := ℂ)).mp h
      rw [he,inner_zero_left,inner_zero_left,mul_zero,sub_zero]
    rw [show c * ⟪e,e⟫_ℂ = ⟪e,f⟫_ℂ from div_mul_cancel₀ _ h,sub_self]
  intro t
  have he : pull hp t e = e := pull_const hp t
  have hc : phase b t * c = c := by
    unfold c
    rw [← mul_div_assoc,← inner_smul_right,← hf t]
    exact congrArg (fun z => z / ⟪e,e⟫_ℂ)
      (show ⟪e,pull hp t f⟫_ℂ = ⟪e,f⟫_ℂ by
        simpa only [he] using (pull hp t).inner_map_map e f)
  change pull hp t (f - c • e) = phase b t • (f - c • e)
  rw [map_sub,map_smul,he,hf,smul_sub,smul_smul,hc]

/-- Spectral criterion for weak mixing.
Joint measurability and invariance give strong continuity. In the
reverse implication it suffices to test centered autocorrelations. -/
theorem spectral_criterion : ψ.EigenConstants μ hp ↔ WeakMixing ψ μ := by
  constructor
  · intro he f g hg
    have hc : ContinuousAction hp := fun x => ψ.strongly_continuous hp x
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [late hp hc (noLine hc he) g hg ‖f‖ ε hε] with T ht
    simpa only [Real.dist_eq, sub_zero] using ht f le_rfl
  intro hw b f hf
  obtain ⟨c,hg,hr⟩ := centered_rotation hp (b := b) (f := f) fun t => by
    rw [phase_eigen]
    exact hf t
  let g := f - c • Lp.const 2 μ (1 : ℂ)
  have h₀ := hw g g ((center_iff g).mp hg)
  have h₁ : Tendsto (fun _ : ℝ => ‖⟪g,g⟫_ℂ‖ ^ 2) atTop (𝓝 0) :=
    h₀.congr' ((eventually_gt_atTop 0).mono fun _ ht => rotating_square hp hr ht)
  have h₂ : ‖⟪g,g⟫_ℂ‖ ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds h₁
  have h₃ : g = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h₂))
  refine ⟨c,?_⟩
  rw [show f = c • Lp.const 2 μ (1 : ℂ) from sub_eq_zero.mp h₃]
  filter_upwards [Lp.coeFn_smul c (Lp.const 2 μ (1 : ℂ)), Lp.coeFn_const 2 μ (1 : ℂ)]
    with x hx he
  simp only [hx, Pi.smul_apply, he, Function.const_apply, smul_eq_mul, mul_one]

end Flows.Framework.TimeMeans
end
