module

public import Flows.Framework.Sections.SectionGridMetric

/-! # Physical distances of the selected endpoints -/

@[expose] public section
open Flows.Framework.SectionCube (Tests)

open Real MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Flows.Framework.SectionGrid
open Sizes
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {S : Surface M} {A : Region S}
    {d : ℕ} {K κ e b δ c D C ρ s N β r a : ℝ}
    {U : CoordinatesMap d S K} {X : A.I → Axis d} {Y : A.J → Axis d}
    {u v : Fin d → ℝ} {I : Set A.I} {J : Set A.J} {H : A.I × A.J → ℝ}

namespace Region

/-- Section distance at fixed past. -/
def distance (A : Region S) (x z : A.I) (y : A.J) :=
  dist (A.point (x,y)) (A.point (z,y))

/-- Physical distance is measurable. -/
theorem measurable_distance [BorelSpace M] (hk : 1 ≤ K)
    (hS : admissible S ⊆ carrier S) (hU : A.Q ⊆ U.domain) :
    Measurable fun q : A.I × A.I × A.J => A.distance q.1 q.2.1 q.2.2 := by
  let := U.chart_countable hk hS hU
  exact (A.chart.measurable.comp (measurable_fst.prodMk measurable_snd.snd)).dist
    (A.chart.measurable.comp measurable_snd)

omit [MetricSpace M] in
/-- Length of each selected step. -/
theorem step_length {x z : A.I} {w : ℝ} (i : Fin d) (hw : 0 < w)
    (h : (x,z) ∈ SectionCube.steps X i u b w) :
    dist (X x) (X z) ≤ d * (2*w) := by
  rw [dist_comm]
  apply diameter_of_coordinates (by positivity)
  intro j
  have hh := h j
  by_cases hj : j = i
  · rw [ite_eq_left hj] at hh
    exact (SectionCube.directed_abs hw.le hh).2.trans (by linarith)
  rw [ite_eq_right hj] at hh
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by have := i.isLt; omega)
  exact (SectionCube.directed_abs le_rfl hh).2.trans (by linarith [div_le_self hw.le hd])

namespace ProductCell
variable (g : A.ProductCell U κ e b δ c D X Y u v I J) (hS : admissible S ⊆ carrier S)
include g hS

/-- Distance and circuit bounds in each product. -/
theorem comparison (he : 0 < e) (hb : 0 < b) (hle : b ≤ e) (h₁ : b*e^(1+κ) ≤ ρ)
    (h₃ : e^(2+κ) ≤ ρ) (hC : pastFactor (10*K^2) ≤ C)
    (hD : d*(10*K^2)^2 + (2*d+1)*(10*K^2) ≤ C)
    {x z : A.I} {y w : A.J} (hx : x ∈ I) (hz : z ∈ I) (hy : y ∈ J) (hw : w ∈ J) :
    A.distance x z w ≤ C * (A.distance x z y + ρ/b) ∧
    |displacement A.shift x z y w| ≤ C * (b*A.distance x z y + ρ) := by
  have hk := g.grid.chart.trans g.grid.scale
  have hr : 0 ≤ ρ := (rpow_nonneg he.le _).trans h₃
  have ht : 0 ≤ pastFactor (10*K^2) := by unfold pastFactor; positivity
  unfold distance
  constructor
  · refine (g.grid.across_pasts hS hk he hx hz hy hw).trans
      (mul_le_mul hC (add_le_add le_rfl ((le_div_iff₀ hb).mpr ?_)) (by positivity)
        (ht.trans hC))
    rwa [mul_comm]
  exact (bound_displacement hk dist_nonneg hb.le he hle (g.grid.metric hS hx hz hy).1
    (cell_diameter hb.le (g.grid.second y hy) (g.grid.second w hw))
    (g.grid.estimate x hx z hz y hy w hw)).trans
      (mul_le_mul hD (add_le_add le_rfl h₃) (by positivity) (ht.trans hC))

/-- The two normalized endpoint measures. -/
theorem endpoints [IsFiniteMeasure A.first] [IsFiniteMeasure A.second]
    (i : Fin d) (hb : 0 < b) (hr : 0 < ρ) (hs : 4*(ρ/b) ≤ b) (hd : δ ≤ ρ/b)
    (hm : b*e^(1+κ) ≤ ρ) (he : 10*K^2 * e^(2+κ) ≤ ρ/10)
    (hc : 0 < c) (hC : (400*d:ℝ)^d*D/c ≤ C)
    (hD : 2*d*(10*K^2)^2+2*(10*K^2)^3 ≤ C) :
    ∃ σ, Contact.Endpoints A.shift A.first A.second A.distance C
      (min ((c*(1/10)^d)^2) (1/2)) b ρ (I,J) σ := by
  refine SectionCube.endpoints i g.future g.past g.fst g.snd (div_pos hr hb) hs hd
    (div_mul_cancel₀ ρ hb.ne').symm hc (min_le_left _ _) (min_le_right _ _) hC ?_ ?_
  · intro x hx z hz hi y hy
    have ha := step_length i (div_pos hr hb) hi
    rw [show (d:ℝ)*(2*(ρ/b)) = 2*d*ρ/b by ring,le_div_iff₀ hb] at ha
    apply le_trans (mul_le_mul_of_nonneg_left (g.grid.metric hS hx hz hy).2 hb.le)
    apply le_trans _ (mul_le_mul_of_nonneg_right hD hr.le)
    linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (10*K^2)),
      mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (10*K^2)^3)]
  intro x hx z hz y hy w hw
  exact (g.grid.estimate _ hx _ hz _ hy _ hw).trans he

end ProductCell
end Region
end Flows.Framework.SectionGrid
end
