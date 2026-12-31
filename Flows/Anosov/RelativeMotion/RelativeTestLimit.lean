module

public import Flows.Anosov.RelativeMotion.RelativeLinearLimit

/-! # Two-interval tests -/

@[expose] public section
open Set Filter Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
variable {J : Set ℝ} {a b y z u t η D : ℝ} {w : ℝ → ℝ}
    {F : ℝ → ℝ → ℝ → ℝ} {L : ℝ → ℝ → ℝ}

/-- Two-interval test.
Compare the values per relative length on two oriented intervals. -/
def test (w : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (y z u t : ℝ) :=
  U y z / ell w y z - U u t / ell w u t

/-- Pointwise convergence.
Evaluate the interval norm limit on a fixed oriented interval. -/
theorem PowerLimit.eval (h : PowerLimit J η F L) (hy : y ∈ J) (hz : z ∈ J) :
    Tendsto (fun v => F v y z) (𝓝[≠] 0) (𝓝 (L y z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : 0 < |z-y|^η + 1 := by positivity
  filter_upwards [h _ (div_pos hε hd)] with v hv
  rw [Real.dist_eq]
  exact (hv y hy z hz).trans_lt ((mul_lt_mul_of_pos_left
    (lt_add_one _) (div_pos hε hd)).trans_eq (div_mul_cancel₀ _ hd.ne'))

/-- Limit of the two-interval quotient.
Cancel the common projection term. -/
theorem PowerLimit.test_limit
    (h : PowerLimit J η (fun v r s => project w a b (F v) r s / v) L)
    (hw : Weight J D w) (hy : y ∈ J) (hz : z ∈ J) (hu : u ∈ J) (ht : t ∈ J)
    (hyz : y < z) (hut : u < t) :
    Tendsto (fun v => test w (F v) y z u t / v) (𝓝[≠] 0) (𝓝 (test w L y z u t)) := by
  have hs := ((h.eval hy hz).div_const (ell w y z)).sub
    ((h.eval hu ht).div_const (ell w u t))
  apply hs.congr'
  filter_upwards with v
  rw [div_right_comm (project w a b (F v) y z),div_right_comm (project w a b (F v) u t),
    ← sub_div, test_cancel (hw.positive hy hz hyz).ne' (hw.positive hu ht hut).ne']
  rfl

/-- Vanishing test.
Identify the value using a fixed positive interval. -/
theorem Weight.zero_test (hw : Weight J D w) (hy : y ∈ J) (hz : z ∈ J)
    (hyz : y < z) (h : test w L y z u t = 0) :
    L y z = L u t / ell w u t * ell w y z :=
  (div_eq_iff (hw.positive hy hz hyz).ne').mp (sub_eq_zero.mp h)

end Flows.Anosov.Relative
