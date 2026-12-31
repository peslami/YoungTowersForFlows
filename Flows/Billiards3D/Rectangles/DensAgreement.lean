import Flows.Billiards3D.Rectangles.DensCombine

/-! # DensAgreement -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Orbit
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam : ℝ} {n₀ N n : ℕ}
    (d : Coded S z β n₀ N C lam)

/-- Pairs agreeing on the prescribed future
interval, with the endpoints included. -/
def agreement (n : ℕ) := {p : (d.block.I × d.block.J) × (d.block.I × d.block.J) |
  Agree (d.block.orbitAt p.1) (d.block.orbitAt p.2) (Icc 0 n)}

/-- Agreement iff. -/
theorem agreement_iff (n : ℕ) (p) : p ∈ d.agreement n ↔
    d.prefixData.key n p.1.1 = d.prefixData.key n p.2.1 :=
  (d.prefix_iff _ _ _ _ _).symm

/-- The agreement sets are measurable and invariant
under exchange. -/
theorem measurable_agreement (n : ℕ) : MeasurableSet (d.agreement n) := by
  let B := fun k => {x | d.prefixData.key n x = k}
  have he : d.agreement n = ⋃ k : Keys T,
      (Prod.fst ∘ Prod.fst) ⁻¹' B k ∩ (Prod.fst ∘ Prod.snd) ⁻¹' B k := by
    ext p
    rw [d.agreement_iff,mem_iUnion]
    constructor
    · exact fun h => ⟨_,h,rfl⟩
    rintro ⟨k,h₁,h₂⟩
    exact Eq.trans h₁ (Eq.symm h₂)
  rw [he]
  exact MeasurableSet.iUnion fun k =>
    (measurable_fst.fst (d.prefixData.cell n k)).inter
      (measurable_snd.fst (d.prefixData.cell n k))

/-- Exchange agreement. -/
theorem exchange_agreement (n : ℕ) : exchange ⁻¹' d.agreement n = d.agreement n := by
  ext p
  rw [mem_preimage,d.agreement_iff,d.agreement_iff]
  exact eq_comm

end Flows.Billiards3D.Section.Coded
