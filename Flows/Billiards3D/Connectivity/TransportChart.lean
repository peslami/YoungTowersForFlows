import Flows.Billiards3D.Connectivity.TransportChartRegion
/-! # Centered regular charts with interior coverage and arbitrary outer localization -/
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

theorem chart_local (hT : T.FiniteHorizon) (hp : x ∈ T.MPos) (hx : x ∈ T.onO (m,d))
    (he : 0 < e) (hi : 2*e ≤ ⟪x.2,T.nrm x.1⟫)
    (hf : RegularPrefix T x n) (hb : RegularPrefix T (T.star x) n)
    {U : Set (X)} (hU : U ∈ 𝓝 x) :
    ∃ F G V h, Region T m F G e n V ∧ 0<h ∧ openCube 0 (2*h) ⊆ V ∧
      (∀ y ∈ V, coordAt (T:=T) (m,d) F G y ∈ U) ∧
      ∀ᶠ y in 𝓝[T.MPos] x, flow0 (offset T) y ∈ box T m F G (openCube 0 h) := by
  obtain ⟨F,hF,_⟩ := cap_around _ (fixed_radius hx) one_pos
  obtain ⟨G,hG,_⟩ := cap_around x.2 hp.1 one_pos
  have h₀ : coordAt (T:=T) (m,d) F G 0 = x := by
    change (T.ctr m d + T.radius m • cap F 0,cap G 0) = x
    rw [hF,hG,smul_inv_smul₀ (T.radius_pos m).ne',add_sub_cancel]
  have h : 2*e ≤ ⟪cap G 0,cap F 0⟫ := by
    rw [hG,hF,← Table.nrm_eq (show ‖x.1-T.ctr m d‖ = T.radius m from hx)]
    exact hi
  obtain ⟨V,h',hr,hp',hv,hu⟩ := centered_region hT hp h₀ he h hf hb hU
  exact ⟨F,G,V,h',hr,hp',hv,hu,local_box hT hp hx hF hG hp'⟩

theorem chart_near (hT : T.FiniteHorizon) (hp : x ∈ T.MPos) (hx : x ∈ T.onO (m,d))
    (he : 0 < e) (hi : 2*e ≤ ⟪x.2,T.nrm x.1⟫)
    (hf : RegularPrefix T x n) (hb : RegularPrefix T (T.star x) n) :
    ∃ F G V h, Region T m F G e n V ∧ 0<h ∧ openCube 0 (2*h) ⊆ V ∧
      ∀ᶠ y in 𝓝[T.MPos] x, flow0 (offset T) y ∈ box T m F G (openCube 0 h) := by
  obtain ⟨F,G,V,h,hr,hp',hv,_,hs⟩ := chart_local hT hp hx he hi hf hb univ_mem
  exact ⟨F,G,V,h,hr,hp',hv,hs⟩

theorem chart_small (hT : T.FiniteHorizon) (hp : x ∈ T.MPos) (hx : x ∈ T.onO (m,0))
    (he : 0 < e) (hi : 2*e ≤ ⟪x.2,T.nrm x.1⟫) {U : Set (X)} (hU : U ∈ 𝓝 x) :
    ∃ F G V h, Region T m F G e 0 V ∧ 0<h ∧ openCube 0 (2*h) ⊆ V ∧
      ∀ y ∈ V, coordAt (T:=T) (m,0) F G y ∈ U := by
  have h₀ (u : X) : RegularPrefix T u 0 := fun _ h => (Nat.not_lt_zero _ h).elim
  obtain ⟨F,G,V,h,hr,hp',hv,hu,_⟩ := chart_local hT hp hx he hi (h₀ _) (h₀ _) hU
  exact ⟨F,G,V,h,hr,hp',hv,hu⟩
end Flows.Billiards3D.Section.Polygon.Passage
