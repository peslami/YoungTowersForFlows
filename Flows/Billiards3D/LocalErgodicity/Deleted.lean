import Flows.Billiards3D.Chains.Regular
/-! # The number of deleted vertices is little-o of the third power -/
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

def deleted (T : Table) (m : Fin T.k) (F G : Frame) (z : Z) (d α K ε : ℝ) (k : ℕ) :=
  let Q := fun i : Vertex k => box T m F G (tile z d i)
  let B := rejected T α (K*(2*d/k))
  Finset.univ.filter fun i => ε * (T.muFlat (offset T)).real (Q i) ≤
    (T.muFlat (offset T)).real (Q i ∩ B)

theorem few_deleted (hT : T.FiniteHorizon) (he : 0 < e) (ha : 0 < α)
    (hk : 0 < K) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ (m : Fin T.k) (F G : Frame) (V : Set (Z)) (z : Z) (d : ℝ),
      Region T m F G e n V → 0 < d → openCube z (2*d) ⊆ V →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop,
        ((deleted T m F G z d α K ε k).card : ℝ) ≤ δ * k^3 := by
  have := Table.isProbabilityMeasure_muFlat (offset_separation hT) (offset_lt hT) hT
  obtain ⟨n,hn⟩ := exceptional_cubes (ι:=Tags) hT he ha hk hε
  refine ⟨n,?_⟩
  intro m F G V z d hv hd hs δ hδ
  have hl := lower_pos hT m he
  let η := δ * lower T m e * (2*d)^3 / 16
  have ht : Tendsto (fun k : ℕ => 2*d/k) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 0] with k h
    exact show (0:ℝ) < 2*d/k by positivity
  filter_upwards [eventually_ge_atTop 2,ht.eventually
    (hn m F G V hv 16 (by norm_num) η (by unfold η;positivity))] with k hk' hu
  have hp : 0 < k := by omega
  have h := hu _ _ (scale_family (T:=T) (m:=m) (F:=F) (G:=G) hd hk' hs)
  rw [retag] at h
  let Q := fun i : Vertex k => box T m F G (tile z d i)
  have hs' (i : Vertex k) : lower T m e * (2*d/k)^4 ≤ (sectionMass).real (Q i) := by
    simpa only [inter_self] using neighbor hT he hv hd hk' hs (i:=i) (j:=i)
      (fun _ => ⟨by omega,by omega⟩)
  have hc := count_cost (Q:=Q) (fun _ => box_meas _ _ _ _ (openCube_meas _ _))
    (lifted_overlap (overlap z hd hp)) hs' (deleted T m F G z d α K ε k)
  apply le_of_mul_le_mul_right _ (show 0 < lower T m e * (2*d/k)^4 by positivity)
  refine hc.trans ((mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 16)).trans ?_)
  apply le_of_eq
  unfold η
  field_simp

end Patch
end Flows.Billiards3D.Section.Polygon
end
