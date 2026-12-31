import Flows.Billiards3D.Mixing.ContactBand

/-! # Distance and displacement on a supported product -/

open Billiard3D Real MeasureTheory Set Filter Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Block
open Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}
    {A : Block S} [MetricSpace A.I] {γ L K κ e b δ c D C ρ : ℝ}
    {U : Chart S K} {X : A.I → Plane} {Y : A.J → Plane}
    {u v : Plane} {I : Set A.I} {J : Set A.J}

/-- Physical size of the selected increments. -/
theorem Grid.short_pair {K' : ℝ} (g : A.Grid U K' κ e b X Y u v I J)
    (hb : 0 < b) (hr : 0 < ρ) (hm : b*e^(1+κ) ≤ ρ)
    (hC : 2*K'^2+2*K'^3 ≤ C) {x z : A.first.support} {y : A.J}
    (hx : x.val ∈ I) (hz : z.val ∈ I)
    (hi : increment u b (ρ/b) (X x.val) (X z.val)) (hy : y ∈ J) :
    b*A.plaqueDist x z y ≤ C*ρ := by
  have hp := zero_lt_one.trans_le (g.chart.trans g.scale)
  have ha := (increment_estimate (div_pos hr hb) hi).2.2
  rw [show 2*(ρ/b) = 2*ρ/b by ring,le_div_iff₀ hb] at ha
  apply le_trans (mul_le_mul_of_nonneg_left (g.metric hx hz hy).2 hb.le)
  apply le_trans _ (mul_le_mul_of_nonneg_right hC hr.le)
  linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg K'),
    mul_le_mul_of_nonneg_left hm (pow_nonneg hp.le 3)]

variable (g : A.Prepared U κ e b δ c D X Y u v I J)
include g

/-- Distance comparison and the circuit bound on each product. -/
theorem Prepared.comparison (h₂ : A.Q2 γ L) (i : A.I) (j : A.J) (t : ℝ)
    (he : 0 < e) (hb : 0 < b) (hle : b ≤ e) (h₁ : b*e^(1+κ) ≤ ρ)
    (h₃ : e^(2+κ) ≤ ρ) (hC : C₈ (10*K^2) ≤ C) (hD : 2*(10*K^2)^2 + 5*(10*K^2) ≤ C)
    {x z : A.first.support} {y w : A.J}
    (hx : x.val ∈ I) (hz : z.val ∈ I) (hy : y ∈ J) (hw : w ∈ J) :
    A.plaqueDist x z w ≤ C * (A.plaqueDist x z y + ρ/b) ∧
    |displacement (A.offsetShift i j t) x z y w| ≤ C * (b*A.plaqueDist x z y + ρ) := by
  have hk := g.grid.chart.trans g.grid.scale
  have hr : 0 ≤ ρ := (Real.rpow_nonneg he.le _).trans h₃
  have hp : 0 ≤ 10*K^2 := by positivity
  have ht : 0 ≤ C₈ (10*K^2) := by unfold C₈; positivity
  rw [offset_circuit h₂]
  unfold plaqueDist
  constructor
  · refine (g.grid.distance_change hk he hx hz hy hw).trans
      (mul_le_mul hC (add_le_add le_rfl ((le_div_iff₀ hb).mpr ?_)) (by positivity)
        (ht.trans hC))
    rwa [mul_comm]
  exact (g.grid.upper hk he hb.le hle hx hz hy hw).trans
    (mul_le_mul hD (add_le_add le_rfl h₃) (by positivity)
      ((show 0 ≤ 2*(10*K^2)^2 + 5*(10*K^2) by positivity).trans hD))

/-- The endpoint criterion for a supported product.
The same constants work for every choice of reference coordinates. -/
theorem Prepared.endpoints [BorelSpace A.I] [SecondCountableTopology A.I]
    [IsFiniteMeasure (Support.core A.first)] [IsFiniteMeasure A.second]
    (h₂ : A.Q2 γ L) (i : A.I) (j : A.J) (t : ℝ)
    (hb : 0 < b) (hr : 0 < ρ) (hs : 4*(ρ/b) ≤ b) (hd : δ ≤ ρ/b)
    (hm : b*e^(1+κ) ≤ ρ) (he : 10*K^2 * e^(2+κ) ≤ ρ/10)
    (hc : 0 < c) (hC : factor c D ≤ C) (hD : 2*(10*K^2)^2+2*(10*K^2)^3 ≤ C) :
    ∃ σ, Contact.Endpoints (A.offsetShift i j t) (Support.core A.first) A.second
      A.plaqueDist C (min ((c/100)^2) (1/2)) b ρ (Subtype.val ⁻¹' I,J) σ := by
  refine square_endpoints (g.supported A) g.past (measurable_subtype_coe g.fst)
    g.snd (div_pos hr hb) hs hd (div_mul_cancel₀ ρ hb.ne').symm hc (min_le_left _ _)
    (min_le_right _ _) hC ?_ ?_
  · intro x hx z hz hi y hy
    exact g.grid.short_pair hb hr hm hD hx hz hi hy
  intro x hx z hz y hy w hw
  rw [offset_circuit h₂]
  exact (g.grid.estimate _ hx _ hz _ hy _ hw).trans he

end Flows.Billiards3D.Section.Block
