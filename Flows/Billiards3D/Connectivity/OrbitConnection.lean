import Flows.Billiards3D.Connectivity.ConnectedDirections
import Flows.Billiards3D.RegularOrbits.SectionShift
import Flows.Billiards3D.Chains.Patch
/-! # Regular representatives of a lifted component -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Passage
open Curvature Pencil
local notation "X" => E3 × E3
variable {T : Table} {x : Positions} {z : Word T} {a : ℕ → Orbit T} {i : ℤ}
  {j : ℕ} {b : Label T} {m : Fin T.k} {u v w : X} {s t : ℝ}

theorem out_mem (T : Table) (m : Fin T.k) (hu : u ∈ Ω) :
    out T m u ∈ T.MPos ∩ T.onO (m,0) := by
  have hs : ‖(out T m u).1 - T.ctr m 0‖ = T.radius m := by
    simp only [out,add_sub_cancel_left,norm_smul,direct_norm (nonzero hu).1,
      Real.norm_eq_abs,abs_of_pos (T.radius_pos _),mul_one]
  refine ⟨⟨direct_norm (nonzero hu).2,m,0,hs,?_⟩,hs⟩
  simp only [out,add_sub_cancel_left,real_inner_smul_right]
  rw [real_inner_comm,direct,direct,real_inner_smul_left,real_inner_smul_right]
  exact mul_pos (T.radius_pos _) (mul_pos (inv_pos.mpr (norm_pos_iff.mpr (nonzero hu).1))
    (mul_pos (inv_pos.mpr (norm_pos_iff.mpr (nonzero hu).2)) hu))

theorem regular_side (w : Orbit T) : clearSide T w.q := by
  have hx : Converges (fun _ => w) w.q w.ball := ⟨fun _ => tendsto_const_nhds,
    fun _ => Eventually.of_forall fun _ => rfl⟩
  have he : state w.q 0 = w.col 0 := by rw [state,orbit_velocity]; rfl
  intro l c
  apply prefix_unmarked hx (n:=l+1) _ l (by omega) c
  intro k _
  rw [he,w.iterate,zero_add]
  exact ⟨w.clear _,w.outgoing _,w.hit _⟩

theorem orbit_good (w : Orbit T) (h : w.col 0 ∈ T.onO (m,0)) :
    w.col 0 ∈ out T m '' good T m := by
  change ‖(w.col 0).1 - T.ctr m 0‖ = T.radius m at h
  obtain ⟨hp,i,d,hs,hi⟩ := w.outgoing 0
  have e : (i,d) = (m,0) := Table.obstacle_unique hs h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  let v := ((w.col 0).1 - T.ctr i 0, (w.col 0).2)
  have hv : v ∈ Ω := by
    change 0 < ⟪(w.col 0).1 - T.ctr i 0, (w.col 0).2⟫
    rw [real_inner_comm]
    exact hi
  have he : out T i v = w.col 0 := by
    simp only [out,v,direct,h,hp,inv_one,one_smul,smul_inv_smul₀ (T.radius_pos i).ne',
      add_sub_cancel,Prod.mk.eta]
  refine ⟨v,⟨hv,fun _ => w,w.q,w.ball,⟨fun _ => tendsto_const_nhds,
    fun _ => Eventually.of_forall fun _ => rfl⟩,?_,Or.inl (regular_side w)⟩,he⟩
  rw [he,state,orbit_velocity]
  rfl

theorem lifted_ae (hT : T.FiniteHorizon) (m : Fin T.k) :
    ∀ᵐ v ∂T.muFlat (offset T), v ∈ flow0 (offset T) '' T.onO (m,0) →
      v ∈ flow0 (offset T) '' (out T m '' good T m) := by
  filter_upwards [regularSection_ae hT] with v hv
  obtain ⟨w,rfl⟩ := hv
  rw [w.shifted hT]
  rintro ⟨y,hy,he⟩
  have eq := (ChartFlux.shift_emb _).injective he
  exact ⟨_,orbit_good w (eq ▸ hy),rfl⟩
end Flows.Billiards3D.Section.Polygon.Passage
end
