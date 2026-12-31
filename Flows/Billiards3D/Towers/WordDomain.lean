import Flows.Billiards3D.Towers.WordSelect

/-! # The supported strips and their first marginal -/

open Set Billiard3D Real MeasureTheory
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Orbit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam γ K : ℝ} {n₀ N k n : ℕ}
    (d : Coded S z β n₀ N C lam) (R : Steps S)

/-- Measure preservation on futures. -/
theorem future_preserves (h₃ : d.block.Spaced k) (v : d.block.J) :
    MeasurePreserving (d.nextFuture R v) d.block.first d.block.first := by
  refine ⟨d.nextFuture_meas R v,?_⟩
  have he : d.nextFuture R v ∘ Prod.fst = Prod.fst ∘ d.block.revisit R.next :=
    funext fun p => (d.block.common_future R h₃ p.1 v p.2).2
  rw [Block.first,Measure.map_map (d.nextFuture_meas R v) measurable_fst,he,
    ← Measure.map_map measurable_fst (d.block.revisit_meas R.next_mass.measurable),
    (d.block.revisit_preserves d.horizon R.next_mass).map_eq]

/-- Positive words. Only a countable set of finite
strings enters the index type. -/
abbrev Positive (v : d.block.J) :=
  {w : ReturnWord T // 0 < d.block.first (d.strip R v w)}

/-- Almost every future belongs to a positive strip. -/
theorem positive_ae (v : d.block.J) :
    ∀ᵐ x ∂d.block.first, 0 < d.block.first (d.strip R v (d.codeAt R v x)) := by
  have h : ∀ w : ReturnWord T, ∀ᵐ x ∂d.block.first, x ∈ d.strip R v w →
      0 < d.block.first (d.strip R v w) := by
    intro w
    by_cases hw : d.block.first (d.strip R v w) = 0
    · have hn : ∀ᵐ x ∂d.block.first, x ∉ d.strip R v w := by
        rw [ae_iff]
        simpa using hw
      exact hn.mono (fun _ hx he => False.elim (hx he))
    exact Filter.Eventually.of_forall fun _ _ => pos_iff_ne_zero.mpr hw
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact hx (d.codeAt R v x) rfl

variable [MetricSpace d.block.I] [BorelSpace d.block.I] [SecondCountableTopology d.block.I]

/-- Supported strip. Retain exactly the supported
futures with a supported successor and the specified word. -/
def band (v : d.block.J) (w : ReturnWord T) : Set d.block.first.support :=
  {x | x.val ∈ d.strip R v w ∧ d.nextFuture R v x.val ∈ d.block.first.support}

omit [SecondCountableTopology d.block.I] in
/-- Measurability before and after the support restriction. -/
theorem band_meas (v : d.block.J) (w : ReturnWord T) :
    MeasurableSet (d.band R v w) :=
  (measurable_subtype_coe (d.strip_meas R v w)).inter
    (((d.nextFuture_meas R v).comp measurable_subtype_coe)
      Measure.isClosed_support.measurableSet)

/-- No mass lost on an individual strip. -/
theorem band_mass (h₃ : d.block.Spaced k) (v : d.block.J) (w : ReturnWord T) :
    Support.core d.block.first (d.band R v w) = d.block.first (d.strip R v w) := by
  have hi := Support.inclusion d.block.first
  have hh := (d.future_preserves R h₃ v).quasiMeasurePreserving.ae
    (Measure.support_mem_ae (μ := d.block.first))
  rw [← hi.measure_preimage (d.strip_meas R v w).nullMeasurableSet]
  apply measure_congr
  filter_upwards [hi.quasiMeasurePreserving.ae hh] with x hx
  exact ⟨fun h => h.1,fun h => ⟨h,hx⟩⟩

/-- Coverage after restriction. -/
theorem band_cover (h₃ : d.block.Spaced k) (v : d.block.J) :
    ∀ᵐ x ∂Support.core d.block.first, x ∈ ⋃ i : d.Positive R v, d.band R v i.val := by
  have hi := (Support.inclusion d.block.first).quasiMeasurePreserving
  have hh := (d.future_preserves R h₃ v).quasiMeasurePreserving.ae
    (Measure.support_mem_ae (μ := d.block.first))
  filter_upwards [hi.ae hh,hi.ae (d.positive_ae R v)] with x hx hp
  exact mem_iUnion.mpr ⟨⟨d.codeAt R v x.val,hp⟩,rfl,hx⟩

omit [BorelSpace d.block.I] [SecondCountableTopology d.block.I] in
/-- Exact disjointness. -/
theorem band_disjoint (v : d.block.J) :
    Pairwise (fun i j : d.Positive R v => Disjoint (d.band R v i.val) (d.band R v j.val)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  exact hij (Subtype.ext (Eq.trans (Eq.symm hi.1) hj.1))

end Flows.Billiards3D.Section.Coded
