module

public import Flows.Anosov.Pressure.PlaqueRate
public import Flows.Anosov.Equilibrium.PlaqueGeometric

/-! # Upper estimates from concatenation -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

open scoped Topology

/-- Upper estimate from a reverse product bound.
Repeat a fixed block and pass to the growth rate along its multiples. -/
theorem repeated_blocks {Z : ℕ → ℝ} (hZ : ∀ n, 0 < Z n)
    (hl : Tendsto (fun n : ℕ => log (Z n) / n) atTop (𝓝 P))
    (hB : 0 < B) (hm : ∀ n m : ℕ, 0 < n → 0 < m → Z n * Z m ≤ B * Z (n+m))
    {n : ℕ} (hn : 0 < n) : Z n ≤ B * exp (n*P) := by
  let u := fun k => log (Z k) - log B
  have hmul (k : ℕ) (hk : 0 < k) : k * u n ≤ u (k*n) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hh := log_le_log (mul_pos (hZ _) (hZ _)) (hm (k*n) n (Nat.mul_pos hk hn) hn)
      rw [log_mul (hZ _).ne' (hZ _).ne',log_mul hB.ne' (hZ _).ne'] at hh
      rw [Nat.succ_mul,Nat.cast_succ]
      unfold u at *
      linarith only [ih,hh]
  have ht : Tendsto (fun k : ℕ => u k / k) atTop (𝓝 P) := by
    simpa only [sub_zero,u,sub_div] using hl.sub (tendsto_const_div_atTop_nhds_zero_nat (log B))
  have hm' : Tendsto (fun k : ℕ => k*n) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hn) tendsto_id
  have hp : 0 < (n:ℝ) := by positivity
  have hle : u n / n ≤ P := by
    apply ge_of_tendsto (ht.comp hm')
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    simp only [Function.comp_apply,Nat.cast_mul]
    rw [le_div_iff₀ (by positivity : 0 < (k:ℝ)*n)]
    convert hmul k hk using 1
    field_simp
  rw [← log_le_log_iff (hZ n) (mul_pos hB (exp_pos _)),log_mul hB.ne' (exp_pos _).ne',log_exp]
  rw [div_le_iff₀ hp] at hle
  unfold u at hle
  linarith only [hle]


end Flows.Anosov.Flow.LeafDistance
