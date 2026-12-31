import Flows.Billiards3D.Tiles.TilePeriodicTiles
import Flows.Billiards3D.Towers.YoungTower

/-! # Restricting the boxes to the future support -/

open Billiard3D Real MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles Motion

/-- Normalized subsquare estimates. -/
theorem SquareBounds.unit {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {F : X → Plane} {u : Plane} {b δ c D : ℝ}
    (h : SquareBounds μ F u b δ c D) {p : Plane} {d : ℝ}
    (hd : δ/200 ≤ d) (hs : Subsquare u b p d) :
    ((μ univ)⁻¹ • μ) (F ⁻¹' square p d) ∈
      Icc (ENNReal.ofReal (c*(d/b)^2)) (ENNReal.ofReal (D*(d/b)^2)) := by
  have he (a : ℝ≥0∞) : (μ univ)⁻¹ * (a * μ univ) = a := by
    rw [mul_left_comm,ENNReal.inv_mul_cancel h.positive.ne' (measure_ne_top _ _),mul_one]
  have hh := h.bounds p d hd hs
  rw [smul_apply,smul_eq_mul]
  exact ⟨(he _).symm.trans_le (mul_le_mul_of_nonneg_left hh.1 (bot_le)),
    (mul_le_mul_of_nonneg_left hh.2 (bot_le)).trans_eq (he _)⟩

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b κ δ c D : ℝ} {U : Chart S K}
namespace Block
variable (A : Block S) [MetricSpace A.I]

/-- Section of the supported block. -/
def carrier := A.point '' {p | p.1 ∈ A.first.support}

/-- Containment in the section. -/
theorem carrier_subset : A.carrier ⊆ A.Q := by
  rintro _ ⟨p,_,rfl⟩
  exact (A.chart p).property

/-- Exact product in the supported coordinates. -/
theorem carrier_product (I : Set A.I) (J : Set A.J) :
    (A.point ∘ A.includePair) '' ((Subtype.val ⁻¹' I) ×ˢ J) =
    (A.point '' (I ×ˢ J)) ∩ A.carrier := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    exact ⟨⟨(x.val,y),h,rfl⟩,⟨(x.val,y),x.property,rfl⟩⟩
  rintro ⟨⟨⟨x,y⟩,h,rfl⟩,⟨p,hp,he⟩⟩
  have : p = (x,y) := A.embedded.injective he
  subst p
  exact ⟨(⟨x,hp⟩,y),h,rfl⟩

variable [BorelSpace A.I] [SecondCountableTopology A.I]

omit [SecondCountableTopology A.I] in
/-- Measurability of the supported block. -/
theorem carrier_measurable : MeasurableSet A.carrier :=
  A.embedded.measurableSet_image' (measurable_fst Measure.isClosed_support.measurableSet)

omit [BorelSpace A.I] in
/-- Exact section mass on the support. -/
theorem carrier_mass [IsFiniteMeasure (flat S)] {E : Set M} (h : E ⊆ A.Q) :
    flat S (E ∩ A.carrier) = flat S E := by
  have hm : ∀ᵐ z ∂A.mass.map A.point, z ∈ A.carrier :=
    A.embedded.ae_map_iff.mpr (A.retained_ae.mono fun p hp => ⟨p,hp,rfl⟩)
  rw [A.mass_map,ae_iff,smul_apply,smul_eq_mul,mul_eq_zero] at hm
  have hh : ∀ᵐ z ∂(flat S).restrict A.Q, z ∈ A.carrier :=
    ae_iff.mpr (hm.resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)))
  apply measure_congr
  filter_upwards [(ae_restrict_iff' A.measurable).mp hh] with z hz
  exact ⟨fun hx => hx.1,fun hx => ⟨hx,hz (h hx)⟩⟩

/-- The first marginal on the actual tower base. -/
theorem Prepared.supported {X : A.I → Plane} {Y : A.J → Plane}
    {u v : Plane} {I : Set A.I} {J : Set A.J}
    (h : A.Prepared U κ e b δ c D X Y u v I J) :
    SquareBounds ((Support.core A.first).restrict (Subtype.val ⁻¹' I))
      (X ∘ Subtype.val) u b δ c D :=
  h.future.pull (Support.inclusion A.first) h.fst

end Block
end Flows.Billiards3D.Section
