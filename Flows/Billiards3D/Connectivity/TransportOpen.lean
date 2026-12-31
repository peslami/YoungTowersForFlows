import Flows.Billiards3D.Connectivity.OutgoingParameters
import Flows.Billiards3D.Tangencies.Prefix
/-! # Relative continuity along a regular segment via the shifted section -/
open Set Billiard3D Real Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Passage
local notation "X" => E3 × E3
variable {T : Table} {a : ℕ → Orbit T} {x : Positions} {z : Word T}
  {y : X} {i : ℤ} {j n : ℕ}

theorem prefix_iff (hT : T.FiniteHorizon) (hp : y ∈ T.MPos) :
    RegularPrefix T y n ↔ T.Fwd n y := by
  refine ⟨fun h i hi => (h i hi).1,fun h i hi => ?_⟩
  have hm := Table.iterate_mem_MPos hT hp i
  exact ⟨h i hi,hm,Table.hasCol_M hT (Table.MPos_subset_M hm)⟩

theorem regular_transport (hT : T.FiniteHorizon) (hp : y ∈ T.MPos) (hr : RegularPrefix T y n) :
    (∀ᶠ u in 𝓝[T.MPos] y, RegularPrefix T u n) ∧
    ContinuousWithinAt (T.F^[n]) T.MPos y := by
  have hg := offset_separation hT
  have hs := offset_lt hT
  have h₀ := offset_pos hT
  have hm := Table.MPos_subset_M hp
  have hd : MapsTo (flow0 (offset T)) T.MPos (T.Sigma (offset T)) :=
    fun _ hy => hg.flow0_mem_sigma hs (Table.MPos_subset_M hy)
  have hf : ContinuousWithinAt (flow0 (offset T)) T.MPos y := (continuous_flow0 _).continuousWithinAt
  have hw := (Table.fwd_flow0 hT hg h₀ hs hm).mpr ((prefix_iff hT hp).mp hr)
  obtain ⟨ho,hc⟩ := Table.fwd_continuous hT hg h₀ hs (hd hp) hw
  constructor
  · have ht := hf.tendsto_nhdsWithin hd
    filter_upwards [ht.eventually ho,self_mem_nhdsWithin] with u hu hu'
    exact (prefix_iff hT hu').mpr ((Table.fwd_flow0 hT hg h₀ hs (Table.MPos_subset_M hu')).mp hu)
  have h := (hc n le_rfl).comp hf hd
  have eq (u : X) (hu : u ∈ T.MPos) : T.F^[n] u =
      (flow0 (-(offset T)) ∘ (T.Fb (offset T))^[n] ∘ flow0 (offset T)) u := by
    rw [Function.comp_apply,Function.comp_apply,
      Table.Fb_iterate hT hg h₀ hs (Table.MPos_subset_M hu),flow0_flow0,add_neg_cancel,flow0_zero']
  exact ((continuous_flow0 (-(offset T))).continuousAt.comp_continuousWithinAt h).congr eq (eq y hp)

theorem prefix_open (hT : T.FiniteHorizon) (hp : y ∈ T.MPos) (hr : RegularPrefix T y n) :
    ∀ᶠ u in 𝓝[T.MPos] y, RegularPrefix T u n :=
  (regular_transport hT hp hr).1
end Flows.Billiards3D.Section.Polygon.Passage
