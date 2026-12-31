import Flows.Billiards3D.Chains.ChartApproximation
/-! # Conull classes in regular charts -/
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

theorem cube_pos (hT : T.FiniteHorizon) (he : 0 < e) (hv : Region T m F G e n V)
    (hd : 0 < d) (hs : openCube z (2*d) ⊆ V) :
    0 < (sectionMass).real (box T m F G (openCube z d)) := by
  have h : openCube z (2*d/2) ⊆ V := by
    rw [mul_div_cancel_left₀ d (by norm_num : (2:ℝ) ≠ 0)]
    exact (show openCube z d ⊆ openCube z (2*d) by
      intro u hu i
      exact ⟨(hu i).1.trans (by linarith),(hu i).2.trans (by linarith)⟩).trans hs
  have g := (mul_pos (lower_pos hT m he) (pow_pos (by positivity : 0 < 2*d) 4)).trans_le
    (lower_bound hT he hv (by positivity : 0 < 2*d) h)
  rwa [mul_div_cancel_left₀ d (by norm_num : (2:ℝ) ≠ 0)] at g

theorem regular (hT : T.FiniteHorizon) (m : Fin T.k) (he : 0 < e) :
    ∃ n : ℕ, ∀ {F G : Frame} {V : Set (Z)} {z : Z} {d : ℝ} {Y : Set (X)},
      Region T m F G e n V → 0 < d → openCube z (2*d) ⊆ V → (∀ᵐ x ∂sectionMass, x ∈ Y) →
      Full (sectionMass) (Chain T Y) (box T m F G (openCube z d)) := by
  have := Table.isProbabilityMeasure_muFlat (offset_separation hT) (offset_lt hT) hT
  obtain ⟨α,K,ha,hk,hr⟩ := ready hT m he
  obtain ⟨C,hC,hg⟩ := global_cost hT ha hk
  have hl := lower_pos hT m he
  have hu := upper_pos hT m
  let ε := lower T m e / 2 / upper T m
  have hε := div_pos (half_pos hl) hu
  have hε' : ε * upper T m < lower T m e := by
    unfold ε
    rw [div_mul_cancel₀ _ hu.ne']
    exact half_lt_self hl
  obtain ⟨n,hn⟩ := exceptional_cubes (ι:=Tags) hT he ha hk hε
  refine ⟨n,?_⟩
  intro F G V z d Y hv hd hs hy
  apply limit_full (R:=Chain T Y) (fun h => h.symm) (fun h g => h.trans g)
    (cube_pos hT he hv hd hs)
  intro δ hδ
  let A := 128*d*(upper T m/lower T m e)
  have hA : 0 < A := by unfold A; positivity
  have ht : Tendsto (fun k : ℕ => 2*d/k) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_gt_atTop 0] with k h
    exact show (0:ℝ) < 2*d/k by positivity
  have hc : ∀ᶠ h in 𝓝[>] (0:ℝ), C*h < δ/2 := by
    have h := (continuous_const (y:=C)).mul continuous_id
    exact mem_nhdsWithin_of_mem_nhds (h.continuousAt.preimage_mem_nhds
      (gt_mem_nhds (show C * (0:ℝ) < δ/2 by simpa using half_pos hδ)))
  obtain ⟨k,hk',h₁,h₂,h₃⟩ := ((eventually_ge_atTop 2).and (ht.eventually
    (hr.and (hc.and (hn m F G V hv 16 (by norm_num) _ (div_pos (half_pos hδ) hA)))))).exists
  obtain ⟨a,ha'⟩ := approx_cell hT he hv hy hd hs hk' rfl h₁ hε hε'
    (h₃ _ _ (scale_family hd hk' hs))
  refine ⟨a,ha'.trans ?_⟩
  change _ + δ/2/A*A ≤ δ
  rw [div_mul_cancel₀ _ hA.ne']
  have hk'' : 0 < k := by omega
  have := (hg (2*d/k) (by positivity)).trans h₂.le
  linarith

end Patch
end Flows.Billiards3D.Section.Polygon
end
