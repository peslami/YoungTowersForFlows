import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Flows.Billiards3D.Endpoints.RayChart

/-! # Injectivity of the differential on the full finite itinerary -/

open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {z : Word T} {n : ℕ} {q v w : E3} {x : E3 × E3}

set_option maxHeartbeats 550000 in
/-- Only the zero velocity has zero terminal differential.
The speed is the norm of the second output. Its derivative and the
derivative of the terminal point therefore vanish simultaneously. -/
theorem ray_zero (hT : T.FiniteHorizon) (hn : 0 < n)
    (hx : (q,v) ∈ passage z (-(n:ℤ)) (n+n))
    (hd : HasDerivAt (fun t : ℝ => (rayChart z n (q,v + t • w)).2) 0 0) :
    w = 0 := by
  let u (t : ℝ) := v + t • w
  have h₀ : u 0 = v := by simp [u]
  have hu : HasDerivAt u w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
  have he : ∀ᶠ t in 𝓝 (0:ℝ), u t ≠ 0 ∧ (q,direct (u t)) ∈ passage z (-(n:ℤ)) (n+n) := by
    have hi : Tendsto (fun t => (q,u t)) (𝓝 0) (𝓝 (q,u 0)) :=
      tendsto_const_nhds.prodMk_nhds hu.continuousAt
    rw [h₀] at hi
    exact (hi.eventually (nearby_rays hT hx)).mono fun _ h => h (passage_start hx).2
  let r (t : ℝ) := (rayChart z n (q,u t)).2
  have hr : HasDerivAt r 0 0 := hd
  have hm : (fun t => ‖u t‖) =ᶠ[𝓝 (0:ℝ)] fun t => ‖r t‖ := by
    filter_upwards [he] with t h
    exact (radial_norm (g := wallNormal _ _ ∘ target z n q) (target_wall hT h.2)).symm
  have hv : ‖u 0‖ = 1 := by rw [h₀]; exact (passage_start hx).1.1
  have hp : r 0 ≠ 0 := norm_ne_zero_iff.mp ((hm.self_of_nhds.symm.trans hv).trans_ne one_ne_zero)
  have hs : HasDerivAt (fun t => ‖u t‖) 0 0 := by
    have h := (norm_diff hp).comp_hasDerivAt 0 hr
    rw [map_zero] at h
    exact h.congr_of_eventuallyEq hm
  have hv' : HasDerivAt (fun t => direct (u t)) w 0 := by
    have h := (hs.inv (by rw [hv]; exact one_ne_zero)).smul hu
    simp [hv] at h
    exact h
  apply terminal_direction (q := q) (z := z) hT hn hv' (he.mono fun _ h => h.2)
  let a := T.ctr (z n).1 (z n).2
  let b := T.radius (z n).1
  have hg : HasDerivAt (fun t => atWall a b (direct (r t))) 0 0 := by
    have h := (direct_diff hp).hasFDerivAt.comp_hasDerivAt 0 hr
    rw [map_zero] at h
    have hh := (h.const_smul b).const_add a
    simp only [smul_zero] at hh
    exact hh
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [he] with t h
  unfold r rayChart
  dsimp only
  have hh := direct_radial (g := wallNormal a b ∘ target z n q) h.1 (target_wall hT h.2)
  rw [hh,Function.comp_apply,atWall_normal (T.radius_pos _)]

/-- Local inversion in the ambient space.
Projection to the first component leaves that component unchanged.
The second component determines the initial velocity by Lemma 319. -/
theorem ray_inverse (hT : T.FiniteHorizon) (hn : 0 < n)
    (hx : x ∈ passage z (-(n:ℤ)) (n+n)) :
    ∃ g : E3 × E3 → E3 × E3,
      g (rayChart z n x) = x ∧ ContDiffAt ℝ 1 g (rayChart z n x) ∧
      ∀ᶠ y in 𝓝 (rayChart z n x), rayChart z n (g y) = y := by
  have hs := rayChart_smooth hT hx
  have hd := (hs.differentiableAt one_ne_zero).hasFDerivAt
  let L := (fderiv ℝ (rayChart z n) x).toLinearMap
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro w hw
    have hg := ((hasFDerivAt_fst (𝕜 := ℝ) (p := rayChart z n x)).comp x hd).unique
      (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
    have h₁ : w.1 = 0 := by
      have he := DFunLike.congr_fun hg w
      change (L w).1 = w.1 at he
      exact he.symm.trans (congrArg Prod.fst hw)
    refine Prod.ext h₁ ?_
    apply ray_zero (z := z) hT hn (show (x.1,x.2) ∈ passage z (-(n:ℤ)) (n+n) from hx)
    let r := fun t : ℝ => (x.1,x.2+t • w.2)
    have ht : HasDerivAt r w 0 := by
      have h := (hasDerivAt_const (0:ℝ) x.1).prodMk
        (((hasDerivAt_id' (0:ℝ)).smul_const w.2).const_add x.2)
      simpa only [one_smul,← h₁,Prod.mk.eta] using h
    have hh := ((hasFDerivAt_snd (𝕜 := ℝ) (p := rayChart z n x)).comp x hd).comp_hasDerivAt_of_eq 0 ht (by simp [r])
    change HasDerivAt _ (L w).2 0 at hh
    rw [hw] at hh
    exact hh
  let e := (LinearEquiv.ofBijective L ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have ha : HasFDerivAt (rayChart z n) e.toContinuousLinearMap x := hd
  exact ⟨_,hs.localInverse_apply_image ha one_ne_zero,hs.to_localInverse ha one_ne_zero,
    (hs.hasStrictFDerivAt ha one_ne_zero).eventually_right_inverse⟩

end Flows.Billiards3D.Section.Polygon
