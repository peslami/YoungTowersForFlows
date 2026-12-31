import Flows.Billiards3D.Visibility.FlightLift
/-! # Positive regular first flights and symmetry -/
open Set Billiard3D MeasureTheory Filter
open scoped Topology RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Visibility
local notation "X" => E3 × E3
variable {T : Table} {i j : Fin T.k} {p : X} {d e : Fin 3 → ℤ}

open Table Passage ChartFlux

/-- The cell measure has full support relative to each central outgoing sphere. -/
theorem central_support (hT : T.FiniteHorizon) (hp : p ∈ T.MPos)
    (hi : p ∈ T.onO (i,0)) {U : Set (X)} (h : U ∈ 𝓝[T.MPos] p) : 0 < T.mu U := by
  have := Table.isProbabilityMeasure_muFlat (offset_separation hT) (offset_lt hT) hT
  apply pos_iff_ne_zero.mpr
  intro hzero
  have hh : ∀ᵐ u ∂T.mu, u ∉ U ∧ ∃ w : Orbit T, w.col 0 = u :=
    (show ∀ᵐ u ∂T.mu, u ∉ U by rw [ae_iff];simpa using hzero).and (ae_orbit hT)
  let A := {u : X | u ∈ T.MPos → u ∈ U}
  have hA : A ∈ 𝓝 p := eventually_nhdsWithin_iff.mp (show ∀ᶠ u in 𝓝[T.MPos] p, u ∈ U from h)
  have hm : ∀ᵐ u ∂T.muFlat (offset T), u ∉ flow0 (offset T) '' A := by
    rw [muFlat_eq (offset_separation hT) (offset_lt hT),(shift_emb _).ae_map_iff]
    filter_upwards [hh] with x hx
    rintro ⟨a,ha,eq⟩
    have he := (shift_emb _).injective eq
    subst a
    obtain ⟨hn,w,rfl⟩ := hx
    exact hn (ha (w.outgoing _))
  obtain ⟨_,ha,hb⟩ := Patch.select (Patch.support hT p ⟨hp,hi⟩ A hA) hm
  exact hb ha

theorem regular_open (hT : T.FiniteHorizon) (hp : p ∈ T.MPos)
    (hi : p ∈ T.onO (i,d)) (hn : T.NoTang p) (hj : T.F p ∈ T.onO (j,e)) :
    ∀ᶠ x in 𝓝[T.MPos] p, x ∈ T.onO (i,d) ∧ T.NoTang x ∧ T.F x ∈ T.onO (j,e) := by
  have hf : MapsTo T.F T.MPos T.MPos := fun _ hu => F_mem_MPos' hT (M_subset_Omega (MPos_subset_M hu))
  have hr : RegularPrefix T p 1 := (prefix_iff hT hp).mpr (fwd_succ.mpr ⟨hn,fwd_zero _⟩)
  obtain ⟨ho,hc⟩ := regular_transport hT hp hr
  rw [Function.iterate_one] at hc
  filter_upwards [same_lift hT hi,ho,(hc.tendsto_nhdsWithin hf).eventually
    (same_lift hT hj)] with x hx hy hz
  exact ⟨hx,(hy 0 zero_lt_one).1,hz⟩

theorem transition_of_regular (hT : T.FiniteHorizon) (hp : p ∈ T.MPos)
    (hi : p ∈ T.onO (i,d)) (hn : T.NoTang p) (hj : T.F p ∈ T.onO (j,e)) :
    Transition T i j := by
  have hi' := on_lift hi (-d)
  rw [add_neg_cancel] at hi'
  have hj' := on_lift hj (-d)
  rw [← F_tshift] at hj'
  have hp' := (mem_MPos_tshift (v:=-d)).mpr hp
  apply central_support hT hp' hi'
  exact (regular_open hT hp' hi' (noTang_tshift.mpr hn) hj').mono fun _ h =>
    ⟨h.1,mem_iUnion.mpr ⟨_,h.2.2⟩⟩

theorem Transition.symm (h : Transition T i j) (hT : T.FiniteHorizon) : Transition T j i := by
  obtain ⟨p,⟨hi,hj⟩,w,rfl⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (show T.mu (T.onO (i,0) ∩ T.F ⁻¹' OnLabel T j) ≠ 0 from h.ne') (ae_restrict_of_ae (ae_orbit hT))
  obtain ⟨v,hv⟩ := mem_iUnion.mp (show T.F (w.col 0) ∈ OnLabel T j from hj)
  have hx := w.outgoing 0
  have hc := w.hit 0
  have hp := star_mem_MPos (F_mem_MPos' hT (M_subset_Omega (MPos_subset_M hx)))
  apply transition_of_regular hT hp (d:=v) (e:=0) hv (noTang_star_F hx hc (w.clear 0))
  rw [(F_star_F hx hc).2.2]
  exact hi
end Flows.Billiards3D.Section.Polygon.Visibility
