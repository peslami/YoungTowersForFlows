import Flows.Billiards3D.Rectangles.DensClose

/-! # DensLimit -/

open MeasureTheory Set Filter Classical
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Density.Prefix.Family
variable {X Y K : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {H : X × Y → ℝ} {r : ℕ → ℝ}
    {P : Prefix X K} {n : ℕ} {x u : X} (F : P.Family μ ν H r)

/-- The density at each point is the limit along
the nested future cells. -/
def version (p : X × Y) := limUnder atTop (fun n => F.approx n p)

variable (hr : ∀ n, 0 ≤ r n) (ht : Tendsto r atTop (𝓝 0))
include hr ht

/-- Limit. -/
theorem limit (p : X × Y) :
    Tendsto (fun n => F.approx n p) atTop (𝓝 (F.version p)) := by
  obtain ⟨v,hv⟩ := F.converges hr ht p
  rwa [version,hv.limUnder_eq]

/-- Measurable. -/
theorem measurable [Countable K] (hH : Measurable H) : Measurable F.version :=
  measurable_of_tendsto_metrizable (f := F.approx) (F.approx_measurable hH)
    (tendsto_pi_nhds.mpr (F.limit hr ht))

/-- The same modulus holds at every common past. -/
theorem modulus (he : P.key n x = P.key n u) (y : Y) :
    |F.version (x,y)-F.version (u,y)| ≤ 2*r n := by
  apply le_of_tendsto ((F.limit hr ht (x,y)).sub (F.limit hr ht (u,y))).abs
  exact (eventually_ge_atTop n).mono fun _ hm => F.close (hr n) he hm hm y

/-- Bounds. -/
theorem bounds {a b : ℝ} (ha : a ≤ 1) (hb : 1 ≤ b)
    (h : ∀ p, H p ∈ Icc a b) (p : X × Y) : F.version p ∈ Icc a b := by
  apply isClosed_Icc.mem_of_tendsto (F.limit hr ht p)
  filter_upwards with n
  simp only [approx]
  split
  · exact h _
  · exact ⟨ha,hb⟩

end Flows.Billiards3D.Section.Density.Prefix.Family
