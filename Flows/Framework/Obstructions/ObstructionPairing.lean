module

public import Flows.Framework.Obstructions.ObstructionTerminal
public import Flows.Framework.Obstructions.ObstructionIntegral

/-! # Pairing the numerator with a terminal test -/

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

variable {k : ℕ}

/-- Residual contribution.
The terminal test uses the original return map. -/
def residual (hk : 0 < k) (b : Option ℕ → ℝ) (n : Option ℕ) (z : ℂ) (j : ℕ) :=
  ∫ x, numerator (T.iterate hk) x₀ (wave (duration (T.iterate hk) x₀ y₀) b n z)
    (initial T y₀ z) x * terminal T y₀ b n z j x ∂T.ν

/-- Analytic residual contribution.
The transfer family uses full blocks. The terminal
phase only needs integrability up to the first block. -/
theorem residual_regular (hk : 0 < k) (h : ∀ x z y v, displacement T.B.shift x z y v = 0)
    (hb : Returns (duration T x₀ y₀) b) (j : ℕ) (ha : 0 < a) (hr : r ≤ a) (hr' : r ≤ 1)
    (hi : Integrable (fun x => Real.exp (a*elapsed T.F T.B.timeS j x)) T.ν)
    (ht : Long (T.iterate hk))
    (hu : ∀ n z, z ∈ Metric.ball (0 : ℂ) r →
      Close (T.iterate hk) (wave (duration (T.iterate hk) x₀ y₀) b n z))
    (hf : Family (T.iterate hk) (Metric.ball (0 : ℂ) r)
      (wave (duration (T.iterate hk) x₀ y₀) b)) :
    Regular (Metric.ball 0 r) (fun n z => residual T x₀ y₀ hk b n z j) := by
  obtain ⟨D,hD,hc⟩ := initial_control (T.iterate hk) y₀
  obtain ⟨K,hK,hbnd⟩ := uniform_numerator (T.iterate hk) D hD
  have hv (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) :=
    hc z ((show ‖z‖ < r by simpa using hz).le.trans hr')
  have he (x : X) := hf.numerator_regular ht hu
    (g := fun _ z => initial T y₀ z) (fun y => Regular.fixed Metric.isOpen_ball
      (by unfold initial; fun_prop)) (fun _ => hv) hD x₀ x
  unfold residual
  apply Regular.integral Metric.isOpen_ball
  · filter_upwards [terminal_regular T x₀ y₀ h hb j r] with x hx
    exact (he x).mul hx
  · intro n z _
    exact ((measurable_numerator (T.iterate hk) x₀ _ (initial_measurable T y₀ z)).mul
      (terminal_measurable T y₀ b n z j)).aestronglyMeasurable
  obtain ⟨H,hH,hb'⟩ := terminal_domination T x₀ y₀ h hb j ha hr hr' hi
  refine ⟨_,hH.const_mul K,?_⟩
  filter_upwards [hb'] with x hx n z hz
  rw [norm_mul]
  exact mul_le_mul (hbnd _ _ ht (hu n z hz) (hv z hz) x₀ x) (hx n z hz) (norm_nonneg _) hK

/-- Value at the origin.
The limiting numerator and terminal test are both one. -/
theorem residual_origin (hk : 0 < k) (hb : b none = 0) (j : ℕ) :
    residual T x₀ y₀ hk b none 0 j = 1 := by
  have hi : initial T y₀ 0 = (fun _ => 1) := by funext x; simp [initial]
  have hu : wave (duration (T.iterate hk) x₀ y₀) b none 0 = (fun _ => 1) := by
    funext i; simp [wave,parameter,hb]
  simp only [residual,hu,hi,(origin (T.iterate hk) x₀ 1).2,terminal,neg_zero,elapsedPhase,
    parameter,hb,Complex.ofReal_zero,zero_mul,zero_add,Complex.exp_zero,one_mul]
  simp [integral_const,Measure.real,T.mass]

end
end Flows.Framework.YoungStructure.Obstruction
