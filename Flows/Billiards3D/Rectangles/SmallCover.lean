import Flows.Billiards3D.Rectangles.SmallCompute
import Flows.Billiards3D.Exchange.Coded

/-! # SmallCover -/

open Billiard3D Billiard3D.Table Real Set Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Window
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {x y : E3 × E3} {r K : ℝ}

open Filter
variable {C lam β : ℝ} {n₀ : ℕ} {z : Orbit T}

/-- A central agreement of length 2N+1 gives
a small diameter even when the reference point is outside
the particular product under consideration. -/
theorem central (hT : T.FiniteHorizon) (S : Projection T M) (h : PairRates T C lam)
    {N : ℕ} {w : Orbit T} (ha : Agree w z (Icc (-(N:ℤ)) N)) :
    dist (w.point S 0) (z.point S 0) ≤ ((1+offset T)*(2*C)) * exp (-lam*N) := by
  have hx := h.interval _ _ _ 0 _ (by omega) (by omega) ha
  simp only [Int.cast_zero,Int.cast_neg,Int.cast_natCast,zero_sub,neg_neg,sub_zero] at hx
  have he := ha.projected (by simp : (0:ℤ) ∈ Icc (-(N:ℤ)) N) hT S
  exact he.trans ((mul_le_mul_of_nonneg_left hx (by have := offset_pos hT; positivity)).trans_eq
    (by ring))

/-- All sufficiently long blocks about the
same reference orbit fit in one fixed chart. The threshold
for the central length is independent of the return spacing. -/
theorem Data.eventually_inside [BorelSpace M] (W : Data T)
    (hc : W.center = z.atSection 0) (S : Projection T M)
    (h : PairRates T C lam) (hK : 3*(1+offset T) ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ d : Coded S z β n₀ N C lam, d.block.Q ⊆ (W.chart S hK).domain := by
  have he : Tendsto (fun n : ℕ => exp (-lam*n)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
      (neg_lt_zero.mpr h.positive))
  have ht := he.const_mul ((1+offset T)*(2*C))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds W.pos)] with N hN d
  rintro p ⟨w,hw,rfl⟩
  change w.point S 0 ∈ ball (S.project W.center) W.radius
  rw [hc,mem_ball]
  exact lt_of_le_of_lt (central W.horizon S h hw.1) hN

end Flows.Billiards3D.Section.Window
