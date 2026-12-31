import Flows.Billiards3D.Exchange.Exchange
import Flows.Billiards3D.Exchange.Normalize

/-! # Product structure from the coordinate and measure conclusions of the exchange bounds -/

open MeasureTheory Set Billiard3D Real
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section

/-- Invariance of the exchange bound under normalization. -/
theorem scaled_exchange {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure (X × Y)} [IsFiniteMeasure μ] {K : ℝ≥0∞}
    (h : (μ.prod μ).map exchange ≤ K • μ.prod μ) (c : ℝ≥0∞) :
    ((c • μ).prod (c • μ)).map exchange ≤ K • (c • μ).prod (c • μ) := by
  rw [Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.map_smul _ exchange_measurable.aemeasurable,
    Measure.map_smul _ exchange_measurable.aemeasurable,smul_comm K c,smul_comm K c]
  intro s
  exact mul_le_mul_right (mul_le_mul_right (h s) c) c

namespace Block

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}
    (A : Block S)

/-- Product density and every marginal identity.
The exchange bound uses the unnormalized section restriction in coordinates.
The same constant bounds the density and its reciprocal. -/
theorem product_of_exchange (hunit : flat S univ = 1) {C : ℝ} (hC : 1 ≤ C)
    (hf : ∀ x y v, Agree (A.orbitAt (x,y)) (A.orbitAt (x,v)) (Ici 0))
    (hb : ∀ y x x', Agree (A.orbitAt (x,y)) (A.orbitAt (x',y)) (Iic 0))
    (hex : let m := (flat S).comap A.point
           (m.prod m).map exchange ≤ ENNReal.ofReal C • m.prod m) :
    ∃ H, A.Q1 H C := by
  have hm := A.mass_one hunit
  have : IsFiniteMeasure (flat S) := ⟨by rw [hunit]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure ((flat S).comap A.point) :=
    ⟨by rw [A.embedded.comap_apply]; exact measure_lt_top _ _⟩
  have h : (A.mass.prod A.mass).map exchange ≤ ENNReal.ofReal C • A.mass.prod A.mass :=
    scaled_exchange hex _
  obtain ⟨hu,hl⟩ := marginals hm h
  have hx : A.first univ = 1 := by
    rw [first,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,hm]
  have hy : A.second univ = 1 := by
    rw [second,Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ,hm]
  have : IsFiniteMeasure A.mass := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure A.first := ⟨by rw [hx]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure A.second := ⟨by rw [hy]; exact ENNReal.one_lt_top⟩
  obtain ⟨H,hH,hbnd,he⟩ := bounded_density (μ := A.mass) (ν := A.first.prod A.second) hC hu hl
  obtain ⟨G,hG,hbG,heq,hi,hj⟩ := normalize hx hy hC hH hbnd
    (by rw [← he]; rfl) (by rw [← he]; rfl)
  refine ⟨G,hf,hb,hx,hy,hG,hbG,he.trans (withDensity_congr_ae ?_),hi,hj⟩
  filter_upwards [heq] with p hp
  rw [hp]

end Block
end Flows.Billiards3D.Section
