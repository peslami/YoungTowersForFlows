import Flows.Billiards3D.Tiles.TileTower
import Flows.Framework.Criteria.ContactBands

/-! # Endpoint measures from intervals of coordinate increments -/

open MeasureTheory Set Filter Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {I : Set X} {J : Set Y} {R : Set (X × X)} {C c b ρ δ w D l : ℝ}

/-- Integrated domination on a single future set. -/
theorem Selected.endpoint (h : Selected (μ.restrict I) R (ENNReal.ofReal D))
    (hD : D ≤ C) {E : Set X} (he : MeasurableSet E) :
    (∫⁻ z in I, target (μ.restrict I) R z E ∂μ) ≤ ENNReal.ofReal C * μ E := by
  have hh := h.domination (g := E.indicator fun _ => 1) (measurable_const.indicator he)
  simp only [lintegral_indicator he,setLIntegral_one] at hh
  exact hh.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hD) (Measure.restrict_le_self E))

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- Concentration on the prescribed future increments. -/
theorem target_steps (hr : MeasurableSet R) (hi : MeasurableSet I) (z : X) :
    ∀ᵐ x ∂target (μ.restrict I) R z, x ∈ I ∧ (z,x) ∈ R :=
  (Measure.ae_smul_measure (ae_restrict_of_ae (ae_restrict_mem hi)) _).and (target_mem hr z)

variable {F : X → Plane} {G : Y → Plane} {u v : Plane} {s : X → Y → ℝ}
    {d : X → X → Y → ℝ}

/-- The two opposite squares test the displacement.
At a fixed anchor the endpoint measure and the normalized past
measures enter as a product. -/
theorem large_endpoints {σ : Measure X} {z : X} (hz : z ∈ I) (hσ : σ univ = 1)
    (ht : ∀ᵐ x ∂σ, x ∈ I ∧ increment u b w (F z) (F x))
    (hg : SquareBounds (ν.restrict J) G v b δ c D) (hj : MeasurableSet J)
    (hw : 0 < w) (hb : 0 < b) (hd : δ ≤ b) (hr : ρ = w*b)
    (hc : 0 < c) (hl : l ≤ (c/100)^2) (hl' : l ≤ 1/2)
    (he : ∀ z ∈ I, ∀ x ∈ I, ∀ y ∈ J, ∀ t ∈ J,
      |displacement s z x y t + inner ℝ (F x-F z) (G t-G y)| ≤ ρ/10) :
    ENNReal.ofReal l ≤ (σ.prod ((Boxes.pastMeasure ν J).prod (Boxes.pastMeasure ν J)))
      {p | l*ρ ≤ |displacement s z p.1 p.2.1 p.2.2|} := by
  obtain ⟨hs,hv⟩ := opposite_mass hg hj hb hd
  have hp := hg.positive
  rw [Measure.restrict_apply_univ] at hp
  have : IsFiniteMeasure ((ν J)⁻¹ • ν.restrict J) := by
    constructor
    rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hp.ne' (measure_ne_top _ _)]
    exact ENNReal.one_lt_top
  have hr' : 0 ≤ ρ := hr.symm ▸ (mul_pos hw hb).le
  have hh := ENNReal.ofReal_le_ofReal hl
  rw [sq,ENNReal.ofReal_mul (by positivity)] at hh
  refine hh.trans (past_tests (P := fun x y t => l*ρ ≤ |displacement s z x y t|) hσ hs hv ?_)
  filter_upwards [ht] with x hx
  intro y hy t ht'
  have hi := increment_circuit hw hb hr hx.2 hy.2 ht'.2 (he z hz _ hx.1 _ hy.1 _ ht'.1)
  exact le_trans (mul_le_mul_of_nonneg_right hl' hr') (by linarith only [hi.1])

/-- Borel endpoint measures at the prescribed radius. -/
theorem square_endpoints (hf : SquareBounds (μ.restrict I) F u b δ c D)
    (hg : SquareBounds (ν.restrict J) G v b δ c D)
    (hi : MeasurableSet I) (hj : MeasurableSet J)
    (hw : 0 < w) (hs : 4*w ≤ b) (hd : δ ≤ w) (hr : ρ = w*b)
    (hc : 0 < c) (hl : l ≤ (c/100)^2) (hl' : l ≤ 1/2) (hC : factor c D ≤ C)
    (hn : ∀ z ∈ I, ∀ x ∈ I, increment u b w (F z) (F x) →
      ∀ y ∈ J, b*d z x y ≤ C*ρ)
    (he : ∀ z ∈ I, ∀ x ∈ I, ∀ y ∈ J, ∀ t ∈ J,
      |displacement s z x y t + inner ℝ (F x-F z) (G t-G y)| ≤ ρ/10) :
    ∃ σ, Contact.Endpoints s μ ν d C l b ρ (I,J) σ := by
  have h := hf.selected hw hs hd hc
  let σ := target (μ.restrict I) (stepsOf F u b w)
  obtain ⟨a,ha,_,ha',_⟩ := h.bounds
  have hm : ∀ᵐ z ∂μ.restrict I, σ z univ = 1 := ha'.mono fun _ hz => target_mass (ha.trans_le hz)
  have ht := target_steps (μ:=μ) h.measurable hi
  refine ⟨σ,fun E he' => ((Measure.measurable_coe he').comp
    (target_meas (μ:=μ.restrict I) h.measurable)).comp measurable_subtype_coe,hm,
    ae_of_all _ fun z => (ht z).mono fun _ hx => hx.1,?_,?_,fun _ hE => h.endpoint hC hE⟩
  · filter_upwards [ae_restrict_mem hi] with z hz
    intro y hy
    exact (ht z).mono fun x hx => hn z hz x hx.1 hx.2 y hy
  filter_upwards [ae_restrict_mem hi,hm] with z hz hz'
  exact large_endpoints hz hz' (ht z) hg hj hw (by linarith only [hs,hw])
    (by linarith only [hs,hw,hd]) hr hc hl hl' he

end Flows.Billiards3D.Section
