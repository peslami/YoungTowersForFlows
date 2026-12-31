import Flows.Billiards3D.LocalErgodicity.LocalClasses
/-! # The neighborhood criterion stated directly on the collision section -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Patch
open ChartFlux Pencil Metric Curvature Grid
local notation "Z" => Plane × Plane
local notation "X" => E3 × E3
variable {T : Table} {m : Fin T.k} {F G : Frame} {z y : Z} {V W : Set (Z)}
  {e d h K α ε L U : ℝ} {n k : ℕ} {Y : Set (X)}
local notation "sectionMass" => T.muFlat (offset T)
open Passage
variable {x : Positions} {a : ℕ → Orbit T} {w : Word T} {p : X}

theorem limit_at (hT : T.FiniteHorizon) (hp : p ∈ T.MPos) :
    ∃ (a : ℕ → Orbit T) (x : Positions) (z : Word T), Converges a x z ∧ state x 0 = p := by
  have := Table.isProbabilityMeasure_muFlat (offset_separation hT) (offset_lt hT) hT
  obtain ⟨i,d,hs,_⟩ := hp.2
  have hi := (Table.mem_MPos_iff.mp hp).2
  have hr (q : X) : RegularPrefix T q 0 := fun _ h => (Nat.not_lt_zero _ h).elim
  have hf : ∃ᶠ x in 𝓝 p, ∃ v : Orbit T, v.col 0 = x := by
    intro hn
    let U := {x : X | ¬ ∃ v : Orbit T, v.col 0 = x}
    have hU : U ∈ 𝓝 p := hn
    obtain ⟨F,G,V,h,hv,hh,hw,hu,_⟩ := chart_local hT hp (m:=i) (d:=d) hs
      (half_pos hi) (by linarith) (hr _) (hr _) hU
    obtain ⟨q,hq,hq'⟩ := select (cube_pos hT (half_pos hi) hv hh hw)
      (box_ae F G hT i (openCube 0 h))
    obtain ⟨v,hv',u,_,he,_⟩ := hq' hq
    exact hu v (hw (fun j => ⟨(hv' j).1.trans (by linarith),(hv' j).2.trans (by linarith)⟩))
      ⟨u.translate d,translate_coord he d⟩
  obtain ⟨q,hq,hw⟩ := exists_seq_forall_of_frequently hf
  choose a ha using hw
  have ht : Tendsto (fun n => (a n).col 0) atTop (𝓝 p) := hq.congr fun n => (ha n).symm
  obtain ⟨R,hR⟩ := Metric.isBounded_range_iff.mp (Metric.isBounded_range_of_tendsto _ ht.fst_nhds)
  have hb (n : ℕ) : ‖(a n).q 0‖ ≤ R + ‖(a 0).q 0‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add_left (by rw [← dist_eq_norm];exact hR n 0) _)
  obtain ⟨x,z,φ,hφ,hx⟩ := contact_subseq hT hb
  exact ⟨_,_,_,hx,tendsto_nhds_unique (hx.state_limit 0) (ht.comp hφ.tendsto_atTop)⟩

theorem side_iff (hT : T.FiniteHorizon) (hp : p ∈ T.MPos) :
    Side T p ↔ ∃ b : Bool, ∀ j : ℕ, T.NoTang (T.F^[j] (turn T b p)) := by
  constructor
  · rintro ⟨a,x,z,hx,rfl,h|h⟩
    · exact ⟨false,fun j => (clear_prefix hT hx hp h (j+1) j (by omega)).1⟩
    have hv := rev_at hT hx hp
    have hm := Table.star_mem_MPos hp
    rw [← hv] at hm
    refine ⟨true,fun j => ?_⟩
    have := (clear_prefix hT hx.reversed hm h (j+1) j (by omega)).1
    rw [hv] at this
    exact this
  obtain ⟨a,x,z,hx,rfl⟩ := limit_at hT hp
  refine fun ⟨b,h⟩ => ⟨a,x,z,hx,rfl,?_⟩
  have hr (n : ℕ) := (prefix_iff (n:=n) hT (turn_mem b hp)).mpr (fun j _ => h j)
  cases b
  · exact Or.inl (fun j => prefix_unmarked hx (hr (j+1)) j (by omega))
  right
  intro j
  have g : RegularPrefix T (T.star (state x 0)) (j+1) := hr _
  rw [← rev_at hT hx hp] at g
  exact prefix_unmarked hx.reversed g j (by omega)

end Patch
end Flows.Billiards3D.Section.Polygon
end
