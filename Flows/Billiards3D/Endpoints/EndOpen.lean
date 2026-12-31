import Flows.Billiards3D.Endpoints.RayInverse

/-! # The range of the finite endpoint chart -/

open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {z : Word T} {n : ℕ} {q v w : E3} {x : E3 × E3}

/-- The two endpoint spheres in the prescribed lift.
The factors can be the same sphere. -/
def walls (z : Word T) (n : ℕ) : Set (E3 × E3) :=
  Metric.sphere (T.ctr (z (-(n:ℤ))).1 (z (-(n:ℤ))).2) (T.radius (z (-(n:ℤ))).1) ×ˢ
  Metric.sphere (T.ctr (z n).1 (z n).2) (T.radius (z n).1)

/-- End normal. -/
def endNormal (z : Word T) (n : ℕ) (y : E3 × E3) :=
  (y.1,wallNormal (T.ctr (z n).1 (z n).2) (T.radius (z n).1) y.2)

/-- Ends walls. -/
theorem ends_walls (hT : T.FiniteHorizon) (hx : x ∈ passage z (-(n:ℤ)) (n+n)) :
    ends T n x ∈ walls z n := by
  have ht := (record_segment hT hx).sphere _ (inside_right n)
  rw [record_end] at ht
  constructor
  · rw [Metric.mem_sphere,dist_eq_norm]
    exact (passage_start hx).2
  rw [Metric.mem_sphere,dist_eq_norm]
  exact ht

/-- Ray chart eq. -/
theorem rayChart_eq (hT : T.FiniteHorizon) (hx : x ∈ passage z (-(n:ℤ)) (n+n)) :
    rayChart z n x = endNormal z n (ends T n x) := by
  have hu := (passage_start hx).1.1
  simp only [rayChart,radialMap,direct,hu,inv_one,one_smul,Function.comp_apply,
    target,Prod.mk.eta,(shoot_eq hT hx).1,endNormal,ends]

/-- Recovery of a nearby unit speed flight.
A local preimage in the ambient space has unit speed if the target
point lies on the second sphere. -/
theorem recover_ray (hT : T.FiniteHorizon) {y : E3 × E3}
    (hy : y ∈ walls z n)
    (hx : (x.1,direct x.2) ∈ passage z (-(n:ℤ)) (n+n))
    (he : rayChart z n x = endNormal z n y) :
    x ∈ passage z (-(n:ℤ)) (n+n) ∧ ends T n x = y := by
  let a := T.ctr (z n).1 (z n).2
  let r := T.radius (z n).1
  have hr : 0 < r := T.radius_pos _
  have ht : ‖y.2-a‖ = r := by rw [← dist_eq_norm]; exact hy.2
  have hv : ‖(endNormal z n y).2‖ = 1 := by
    change ‖r⁻¹ • (y.2-a)‖ = 1
    rw [norm_smul,ht,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  rw [← he] at hv
  have hs : ‖x.2‖ = 1 :=
    (radial_norm (g := wallNormal a r ∘ target z n x.1) (x := x.2)
      (target_wall hT hx)).symm.trans hv
  simp only [direct,hs,inv_one,one_smul,Prod.mk.eta] at hx
  have he₁ := congrArg Prod.fst he
  refine ⟨hx,Prod.ext he₁ ?_⟩
  rw [rayChart_eq hT hx] at he
  have h := congrArg (fun w : E3 × E3 => atWall a r w.2) he
  change atWall a r (wallNormal a r (ends T n x).2) = atWall a r (wallNormal a r y.2) at h
  rwa [atWall_normal hr,atWall_normal hr] at h

/-- Local section of the map to the two endpoints.
The local inverse on the two spheres is the restriction of a
continuously differentiable map of ambient spaces. -/
theorem ends_local (hT : T.FiniteHorizon) (hn : 0 < n)
    (hx : x ∈ passage z (-(n:ℤ)) (n+n)) :
    ∃ f : E3 × E3 → E3 × E3,
      f (ends T n x) = x ∧ ContDiffAt ℝ 1 f (ends T n x) ∧
      ∀ᶠ y in 𝓝[walls z n] (ends T n x),
        f y ∈ passage z (-(n:ℤ)) (n+n) ∧ ends T n (f y) = y := by
  obtain ⟨g,hg,hs,hi⟩ := ray_inverse hT hn hx
  rw [rayChart_eq hT hx] at hg hs hi
  have hc : ContDiffAt ℝ 1 (endNormal z n) (ends T n x) := by
    unfold endNormal wallNormal
    fun_prop
  have hd := hs.comp (ends T n x) hc
  have ht := hd.continuousAt.tendsto
  rw [Function.comp_apply,hg] at ht
  refine ⟨g ∘ endNormal z n,hg,hd,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (ht.eventually (nearby_rays hT hx)).filter_mono nhdsWithin_le_nhds,
    (hc.continuousAt.eventually hi).filter_mono nhdsWithin_le_nhds] with y hy ha he
  have hm : g (endNormal z n y) ∈ T.onO (z (-(n:ℤ))) := by
    have h₁ := congrArg Prod.fst he
    change (g (endNormal z n y)).1 = y.1 at h₁
    unfold Table.onO
    simp only [mem_ofPred_eq,h₁,← dist_eq_norm]
    exact hy.1
  exact recover_ray hT hy (ha hm).2 he

/-- The endpoint image is relatively open. -/
theorem endRange_open (hT : T.FiniteHorizon) (hn : 0 < n) {y : E3 × E3}
    (hy : y ∈ endRange z n) : endRange z n ∈ 𝓝[walls z n] y := by
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨f,_,_,hf⟩ := ends_local hT hn hx
  filter_upwards [hf] with u hu
  exact ⟨f u,hu⟩

end Flows.Billiards3D.Section.Polygon
