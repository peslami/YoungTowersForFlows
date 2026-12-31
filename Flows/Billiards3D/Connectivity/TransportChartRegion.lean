import Flows.Billiards3D.Connectivity.TransportChartCover
import Flows.Billiards3D.ExceptionalVolume.SheetBand
/-! # A regular compact chart of prescribed two-sided depth -/
open Set Billiard3D Real Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Passage
local notation "X" => E3 × E3
variable {T : Table} {a : ℕ → Orbit T} {x : Positions} {z : Word T}
  {y : X} {i : ℤ} {j n : ℕ}
open ChartFlux Pencil Metric Curvature
local notation "Z" => Plane × Plane
variable {x : X} {m : Fin T.k} {d : Fin 3 → ℤ} {e h : ℝ} {F G : Frame}

theorem incident_true (m : Fin T.k) (d : Fin 3 → ℤ) (F G : Frame) (u : Z) :
    incident (T:=T) (m,d) F G true u = T.star (coordAt (T:=T) (m,d) F G u) := by
  unfold incident
  rw [start_past (T.radius_pos _),Table.star,
      Table.nrm_eq (coord_sphere (T:=T) (m,d) F G u),starAt]
  rfl

theorem chart_prefixes (hT : T.FiniteHorizon) (hp : x ∈ T.MPos)
    (h₀ : coordAt (T:=T) (m,d) F G 0 = x)
    (hf : RegularPrefix T x n) (hb : RegularPrefix T (T.star x) n) :
    ∀ᶠ u in 𝓝 (0 : Z), 0 < ⟪cap G u.2,cap F u.1⟫ →
      ∀ r : Bool, RegularPrefix T (incident (T:=T) (m,0) F G r u) n := by
  have h₁ := eventually_nhdsWithin_iff.mp (prefix_open hT hp hf)
  have h₂ := eventually_nhdsWithin_iff.mp (prefix_open hT (Table.star_mem_MPos hp) hb)
  rw [← h₀] at h₁ h₂
  have c₁ : Continuous (coordAt (T:=T) (m,d) F G) :=
    incident_cont (T:=T) (m,d) F G false
  rw [← incident_true] at h₂
  filter_upwards [(c₁.tendsto 0).eventually h₁,
    ((incident_cont (T:=T) (m,d) F G true).tendsto 0).eventually h₂] with u hu hv h r
  have hm : coordAt (T:=T) (m,0) F G u ∈ T.MPos := by
    refine ⟨cap_unit G _,m,0,coord_sphere (T:=T) (m,0) F G u,?_⟩
    change 0 < ⟪cap G u.2,T.ctr m 0 + T.radius m • cap F u.1 - T.ctr m 0⟫
    rw [add_sub_cancel_left,real_inner_smul_right]
    exact mul_pos (T.radius_pos _) h
  rw [incident_true] at hv
  rw [← tshift_coord] at hu hv
  rw [Table.star_tshift (Table.MPos_subset_M hm)] at hv
  cases r with
  | false => exact (prefix_tshift _ _ _ _).mp (hu (Table.mem_MPos_tshift.mpr hm))
  | true =>
    rw [incident_true]
    exact (prefix_tshift _ _ _ _).mp (hv (Table.mem_MPos_tshift.mpr (Table.star_mem_MPos hm)))

theorem centered_region (hT : T.FiniteHorizon) (hp : x ∈ T.MPos)
    (h₀ : coordAt (T:=T) (m,d) F G 0 = x) (he : 0 < e)
    (hi : 2*e ≤ ⟪cap G 0,cap F 0⟫)
    (hf : RegularPrefix T x n) (hb : RegularPrefix T (T.star x) n)
    {U : Set (X)} (hU : U ∈ 𝓝 x) :
    ∃ V h, Region T m F G e n V ∧ 0<h ∧ openCube 0 (2*h) ⊆ V ∧
      ∀ y ∈ V, coordAt (T:=T) (m,d) F G y ∈ U := by
  have c : ContinuousAt (fun u : Z => ⟪cap G u.2,cap F u.1⟫) 0 :=
    ((cap_smooth G _).continuousAt.comp continuousAt_snd).inner
      ((cap_smooth F _).continuousAt.comp continuousAt_fst)
  have hl : e < ⟪cap G (0 : Z).2,cap F (0 : Z).1⟫ :=
    lt_of_lt_of_le (by linarith) hi
  have c₁ : Continuous (coordAt (T:=T) (m,d) F G) :=
    incident_cont (T:=T) (m,d) F G false
  rw [← h₀] at hU
  have hw : ∀ᶠ u in 𝓝 (0 : Z), (e ≤ ⟪cap G u.2,cap F u.1⟫) ∧
      (∀ r : Bool, RegularPrefix T (incident (T:=T) (m,0) F G r u) n) ∧
      coordAt (T:=T) (m,d) F G u ∈ U ∧ u ∈ disk ×ˢ disk := by
    filter_upwards [c.eventually (lt_mem_nhds hl),chart_prefixes hT hp h₀ hf hb,
      (c₁.tendsto 0).eventually (eventually_mem_set.mpr hU),closedBall_mem_nhds _ one_pos]
      with u hu hr hw hD
    have h : max (dist u.1 0) (dist u.2 0) ≤ 1 := mem_closedBall.mp hD
    exact ⟨hu.le,hr (he.trans hu),hw,mem_closedBall.mpr (max_le_iff.mp h).1,
      mem_closedBall.mpr (max_le_iff.mp h).2⟩
  obtain ⟨δ,hδ,h⟩ := nhds_basis_closedBall.mem_iff.mp hw
  refine ⟨closedBall 0 δ,δ/2,⟨isCompact_closedBall _ _,fun _ hu => (h hu).2.2.2,
    fun _ hu => (h hu).1,fun _ hu => (h hu).2.1⟩,half_pos hδ,?_,fun _ hu => (h hu).2.2.1⟩
  rw [show 2*(δ/2) = δ by ring]
  exact ((open_sub_closed _ _).trans (circumscribed _ hδ)).trans ball_subset_closedBall

end Flows.Billiards3D.Section.Polygon.Passage
