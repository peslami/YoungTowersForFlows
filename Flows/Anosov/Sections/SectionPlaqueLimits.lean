module

public import Flows.Anosov.Sections.SectionBothMeans

/-! # The limiting average along two complementary plaques -/

@[expose] public section
open Set MeasureTheory Filter Real Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F g : M → ℝ} {u : ℕ → ℝ} {K : ℝ} {b : Chart M} {D : Set Coordinates}

/-- Comparison of limiting averages.
A fixed multiplicative loss on the exponentials gives a vanishing
additive error after division by elapsed time. -/
theorem limit_compare {f h : ℕ → ℝ} {a d : ℝ}
    (hu : Tendsto u atTop atTop) (hp : ∀ n, 0 < u n)
    (hf : Tendsto (fun n => (u n)⁻¹ * f n) atTop (𝓝 a))
    (hh : Tendsto (fun n => (u n)⁻¹ * h n) atTop (𝓝 d))
    (hK : 0 < K) (he : ∀ n, exp (f n) ≤ K * exp (h n)) : a ≤ d := by
  have ht : Tendsto (fun n => (u n)⁻¹ * log K) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hu).mul_const (log K)
  rw [← zero_add d]
  apply le_of_tendsto_of_tendsto hf (ht.add hh)
  filter_upwards with n
  have hl := log_le_log (exp_pos _) (he n)
  rw [log_exp,log_mul hK.ne' (exp_pos _).ne',log_exp] at hl
  simpa only [mul_add] using mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr (hp n).le)

/-- Agreement of the two averages. -/
def Agrees (A : Flow M) (F g : M → ℝ) (u : ℕ → ℝ) (p : M) :=
  Tendsto (fun n => mean A F (u n) p) atTop (𝓝 (g p)) ∧
  Tendsto (fun n => mean A F (u n) (A.act (-u n) p)) atTop (𝓝 (g p))

/-- Constancy along the two plaques.
The past comparison fixes the stable label, and the future comparison
fixes the unstable label. -/
theorem Agrees.same (hu : Tendsto u atTop atTop) (hp : ∀ n, 0 < u n)
    (hK : 0 < K) (hv : ∀ n, Variation b D K (past A F 1 (u n)) (future A F 1 (u n)))
    {x y : Coordinates} (hx : x ∈ D) (hy : y ∈ D)
    (fx : Agrees A F g u (b.symm x)) (fy : Agrees A F g u (b.symm y))
    (h : x.1.1 = y.1.1 ∨ x.1.2 = y.1.2) : g (b.symm x) = g (b.symm y) := by
  have aux (p q : Coordinates) (h₁ : p ∈ D) (h₂ : q ∈ D)
      (fp : Agrees A F g u (b.symm p)) (fq : Agrees A F g u (b.symm q))
      (he : p.1.1 = q.1.1 ∨ p.1.2 = q.1.2) : g (b.symm p) ≤ g (b.symm q) := by
    rcases he with he|he
    · apply limit_compare hu hp fp.1 fq.1 hK
      exact fun n => by simpa only [future,one_mul] using (hv n p h₁ q h₂).2 he.symm
    apply limit_compare hu hp fp.2 fq.2 hK
    exact fun n => by simpa only [past,one_mul] using (hv n p h₁ q h₂).1 he.symm
  exact le_antisymm (aux x y hx hy fx fy h) (aux y x hy hx fy fx (h.imp Eq.symm Eq.symm))
