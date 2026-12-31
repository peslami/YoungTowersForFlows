module

public import Flows.Framework.Obstructions.ObstructionEndpoints
public import Flows.Framework.Obstructions.ObstructionIntegral

/-! # Analyticity of the terminal tests -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Past Tower
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)
    (x₀ : X) (y₀ : Y)


variable {b : Option ℕ → ℝ} {z : ℂ} {n : Option ℕ} {f g : X → ℂ} {D G : ℝ}

variable {a r : ℝ}

/-- Measurability of the residual test. -/
theorem terminal_measurable (b : Option ℕ → ℝ) (n : Option ℕ) (z : ℂ) (j : ℕ) :
    Measurable (terminal T y₀ b n z j) :=
  (measurable_elapsedPhase T y₀ _ _).mul
    ((initial_measurable T y₀ _).comp (T.strips.invariant.measurable.iterate _))

/-- Pointwise analyticity for almost every future.
The same set of futures works throughout the disk. -/
theorem terminal_regular (h : ∀ x z y v, displacement T.B.shift x z y v = 0)
    (hb : Returns (duration T x₀ y₀) b) (j : ℕ) (r : ℝ) :
    ∀ᵐ x ∂T.ν, Regular (Metric.ball 0 r) fun n z => terminal T y₀ b n z j x := by
  filter_upwards [cost_full T x₀ y₀ h hb] with x hx
  have he : Regular (Metric.ball 0 r)
      (fun n z => elapsedPhase T y₀ (parameter b n z) j x) := by
    refine ⟨fun n => by unfold elapsedPhase parameter; fun_prop,fun z _ => ?_⟩
    have hm : Continuous (fun w : ℂ => Complex.exp (-w*cost T y₀ j x)) := by fun_prop
    have hv := (((hx j).2).comp (tendsto_fst (g := 𝓝 z))).mul
      ((hm.tendsto z).comp tendsto_snd)
    simp only [comp_def,one_mul,← Complex.exp_add] at hv
    simp only [elapsedPhase,parameter,hb.zero,Complex.ofReal_zero,zero_mul,zero_add,
      neg_add,add_mul,neg_mul]
    simpa only [neg_mul] using hv
  exact he.mul (Regular.fixed Metric.isOpen_ball (a := fun z => initial T y₀ (-z) (T.F^[j] x))
    (by unfold initial; fun_prop))

/-- Integrable majorant on a disk.
The terminal correction is bounded independently of
the residual return count. -/
theorem terminal_domination (h : ∀ x z y v, displacement T.B.shift x z y v = 0)
    (hb : Returns (duration T x₀ y₀) b) (j : ℕ) (ha : 0 < a) (hr : r ≤ a) (hr' : r ≤ 1)
    (hi : Integrable (fun x => Real.exp (a*elapsed T.F T.B.timeS j x)) T.ν) :
    ∃ H : X → ℝ, Integrable H T.ν ∧ ∀ᵐ x ∂T.ν, ∀ n z, z ∈ Metric.ball (0 : ℂ) r →
      ‖terminal T y₀ b n z j x‖ ≤ H x := by
  obtain ⟨D,hD,hc⟩ := initial_control T y₀
  obtain ⟨K,hK⟩ := T.bounded
  refine ⟨_,(hi.mul_const (Real.exp (a*(2*K)))).mul_const D,?_⟩
  filter_upwards [cost_full T x₀ y₀ h hb] with x hx n z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  unfold terminal
  rw [norm_mul,elapsed_norm]
  refine mul_le_mul ?_ ((hc _ (by rw [norm_neg]; exact hz.le.trans hr')).bound _)
    (norm_nonneg _) (by positivity)
  rw [← Real.exp_add,← mul_add]
  apply Real.exp_le_exp.mpr
  have hl : 0 ≤ cost T y₀ j x :=
    (mul_nonneg (Nat.cast_nonneg _) T.positive.le).trans (hx j).1
  refine (mul_le_mul_of_nonneg_right ((neg_le_abs _).trans
    ((Complex.abs_re_le_norm z).trans (hz.le.trans hr))) hl).trans ?_
  apply mul_le_mul_of_nonneg_left _ ha.le
  unfold cost correction
  linarith [(abs_le.mp (hK x y₀)).2,(abs_le.mp (hK (T.F^[j] x) y₀)).1]

/-- Essential bound to the right.
All residual counts admit the same bound on the right half of the disk. -/
theorem terminal_right (h : ∀ x z y v, displacement T.B.shift x z y v = 0)
    (hb : Returns (duration T x₀ y₀) b) (n : Option ℕ) (j : ℕ) (hz : 0 < z.re)
    (hr : ‖z‖ ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ x ∂T.ν, ‖terminal T y₀ b n z j x‖ ≤ D := by
  obtain ⟨D,hD,hc⟩ := initial_control T y₀
  refine ⟨D,hD,?_⟩
  filter_upwards [cost_full T x₀ y₀ h hb] with x hx
  rw [terminal,norm_mul,elapsed_norm]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le)
      ((mul_nonneg (Nat.cast_nonneg _) T.positive.le).trans (hx j).1)))).trans
    ((hc _ (by rw [norm_neg]; exact hr)).bound _)

end
end Flows.Framework.YoungStructure.Obstruction
