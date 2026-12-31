import Flows.Billiards3D.Transport.TransportBase

/-! # Flight lengths and curvature on the closure of retained labels -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open History Guard Angular
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3

namespace Disk
variable {D : Disk} {k : ℕ} {p : Label}

variable {U : Bounds} {i : Fin D.T.k} {z : Fin 3 → ℤ}

/-- Phase space and one section step. -/
theorem Ready.omega (h : D.Ready U) (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (k : ℕ) : D.pos k p ∈ D.T.Omega ∧
      D.pos (k+1) p = D.T.Fb D.P.sf (D.pos k p) ∧ (k ≠ 0 → D.pos k p ∈ D.T.Sigma D.P.sf) := by
  obtain ⟨_,hε,hgeo⟩ := h.margin
  obtain ⟨hp,hc,ht⟩ := hgeo.rays hε h.tilt p.1 hu p.2 (Ioo_subset_Icc_self hl)
  exact ⟨state_omega h.adm hp hc ht k,state_step h.adm hp hc ht k,
    state_section h.adm hp hc ht⟩

/-- Minimum time from the plane to the next impact. -/
theorem Ready.initial_flight (h : D.Ready U) (hu : p.1 ∈ ball D.z D.δ)
    (hl : p.2 ∈ Ioo (0:ℝ) 1) : D.P.sf ≤ D.T.tau1 (D.pos 0 p) := by
  obtain ⟨ε,hε,hgeo⟩ := h.margin
  obtain ⟨_,ht,hc⟩ := hgeo _ hu _ (h.inside hl).le
  obtain ⟨i,z,hj⟩ := isCol_tau1 (h.adm.const.flight _ (h.omega hu hl 0).1).1
  by_contra! he
  have hg := hc (time D.τ D.z (p.2 • D.a) p.1 + D.T.tau1 (D.pos 0 p))
    ⟨by linarith [(abs_le.mp ht).1,hj.1],by linarith [(abs_le.mp ht).2]⟩ i z
  rw [front,add_smul,← add_assoc,sub_add_cancel] at hg
  have hy : D.pos 0 p = (D.F.Q p.1,velocity D.F D.g (p.2 • D.a) p.1) := by
    simp [pos,sectionMap,History.raw,state]
  have hz := hj.2.1
  rw [hy] at hg hz
  rw [hz] at hg
  linarith

/-- Allowed time interval for the angular bounds. -/
theorem Ready.flight (h : D.Ready U) (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (k : ℕ) : D.T.tau1 (D.pos k p) ∈ Icc U.Q.sf U.Q.τmax := by
  rw [U.sf,U.time,← h.params]
  obtain ⟨ho,_,hs⟩ := h.omega hu hl k
  refine ⟨?_,(h.adm.const.flight _ ho).2⟩
  by_cases hk : k = 0
  · subst k; exact h.initial_flight hu hl
  have he := (roof_bounds h.adm (hs hk)).1
  unfold roof at he
  have hh : D.P.τmin = 4*D.P.sf := by unfold TableConst.sf; ring
  linarith [D.P.sf_pos]

/-- Uniform admissibility of the ray. -/
theorem Ready.ray (h : D.Ready U) (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (hc : p ∈ closure (D.live (k+1)))
    {i : Fin D.T.k} {z : Fin 3 → ℤ}
    (hi : D.T.IsCol (D.pos k p) i z (D.T.tau1 (D.pos k p))) :
    Angular.ray U.Q (hit hi) (D.K k p) ∈ Angular.Reflection.domain U.Q := by
  have hc' : p ∈ closure (D.live k) := closure_mono (retained_mono (Nat.le_succ k)) hc
  obtain ⟨hb,hK,_⟩ := cone_data (h.cone hu hl hc')
  exact ray_mem _ (D.T.radius_pos i) (h.omega hu hl k).1.2.1 (h.flight hu hl k) hb hK

end Disk
end Flows.Billiards3D.Front.Rotation.Transport
