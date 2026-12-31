import Flows.Billiards3D.Chains.Regular
import Flows.Billiards3D.Connectivity.GrazingConnection
import Flows.Billiards3D.Connectivity.TransportChart
/-! # Full support and physical limits on a component -/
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

theorem support (hT : T.FiniteHorizon) (p : X) (hp : p ∈ T.MPos ∩ T.onO (m,0))
    (U : Set (X)) (hU : U ∈ 𝓝 p) : 0 < (sectionMass).real (flow0 (offset T) '' U) := by
  have := Table.isProbabilityMeasure_muFlat (offset_separation hT) (offset_lt hT) hT
  have ha := (Table.mem_MPos_iff.mp hp.1).2
  obtain ⟨F,G,V,h,hr,hh,hs,hl⟩ := chart_small hT hp.1 hp.2 (half_pos ha) (by linarith) hU
  have hpos := cube_pos hT (half_pos ha) hr hh hs
  have sub : box T m F G (openCube 0 h) ≤ᵐ[sectionMass] flow0 (offset T) '' U := by
    filter_upwards [box_ae F G hT m (openCube 0 h)] with x hx hx'
    obtain ⟨v,hv,w,_,he,rfl⟩ := hx hx'
    rw [w.shifted hT,he]
    exact mem_image_of_mem _ (hl v (hs (fun i =>
      ⟨(hv i).1.trans (by linarith),(hv i).2.trans (by linarith)⟩)))
  exact hpos.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub))

theorem witness (hT : T.FiniteHorizon) (m : Fin T.k) : Witness T m := by
  have := Table.isProbabilityMeasure_muFlat (offset_separation hT) (offset_lt hT) hT
  intro u hu
  let p := out T m u
  have hp : ∃ᶠ x in 𝓝 p, ∃ v : Orbit T, v.col 0 = x := by
    rw [Filter.Frequently]
    intro h
    let U := {x : X | ¬ ∃ v : Orbit T, v.col 0 = x}
    have hU : U ∈ 𝓝 p := h
    obtain ⟨x,⟨y,hy,he⟩,v,hv⟩ := select (support hT p (out_mem T m hu) U hU) (regularSection_ae hT)
    rw [v.shifted hT] at hv
    exact hy ⟨v,(shift_emb _).injective (hv.trans he.symm)⟩
  obtain ⟨q,hq,hw⟩ := exists_seq_forall_of_frequently hp
  choose a ha using hw
  have ht : Tendsto (fun n => (a n).col 0) atTop (𝓝 p) := hq.congr fun n => (ha n).symm
  obtain ⟨R,hR⟩ := Metric.isBounded_range_iff.mp (Metric.isBounded_range_of_tendsto _ ht.fst_nhds)
  have hb (n : ℕ) : ‖(a n).q 0‖ ≤ R + ‖(a 0).q 0‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add_left (by rw [← dist_eq_norm];exact hR n 0) _)
  obtain ⟨x,z,φ,hφ,hx⟩ := contact_subseq hT hb
  exact ⟨_,_,_,hx,tendsto_nhds_unique (hx.state_limit 0) (ht.comp hφ.tendsto_atTop)⟩

end Patch
end Flows.Billiards3D.Section.Polygon
end
