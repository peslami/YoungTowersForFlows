import Flows.Billiards3D.Endpoints.RayScore

/-! # Radial extension of the two positions -/

open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {z : Word T} {n : ℕ} {q v w : E3} {x : E3 × E3}

/-- Endpoint map in ambient coordinates.
The first component is the initial position. The second component is
the terminal unit normal multiplied by the initial speed. -/
def rayChart (z : Word T) (n : ℕ) (x : E3 × E3) :=
  (x.1,radialMap
    (wallNormal (T.ctr (z n).1 (z n).2) (T.radius (z n).1) ∘ target z n x.1) x.2)

/-- Nearby rays on the same starting sphere. -/
theorem nearby_rays (hT : T.FiniteHorizon) (hx : x ∈ passage z (-(n:ℤ)) (n+n)) :
    ∀ᶠ y : E3 × E3 in 𝓝 x, y ∈ T.onO (z (-(n:ℤ))) →
      y.2 ≠ 0 ∧ (y.1,direct y.2) ∈ passage z (-(n:ℤ)) (n+n) := by
  obtain ⟨hm,hb⟩ := passage_start hx
  obtain ⟨hu,i,a,hs,hc⟩ := hm
  have ht : (i,a) = z (-(n:ℤ)) := Table.onO_unique (x := x) hs hb
  have hn : x.2 ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  let g (y : E3 × E3) := (y.1,direct y.2)
  have h : ContinuousAt g x := continuousAt_fst.prodMk
    ((direct_diff hn).continuousAt.comp continuousAt_snd)
  have he : g x = x := by simp [g,direct,hu]
  have ho : Continuous (fun y : E3 × E3 => ⟪y.2,y.1-T.ctr i a⟫) := by fun_prop
  have hr : ∀ᶠ y in 𝓝 x, ⟪(g y).2,(g y).1-T.ctr i a⟫ > 0 :=
    (ho.continuousAt.comp h).eventually_const_lt (by rw [Function.comp_apply,he]; exact hc)
  obtain ⟨U,hU,hxU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (show passage z (-(n:ℤ)) (n+n) ∈ 𝓝[T.MPos] x from (passage_open hT hx).1)
  have h₁ : U ∈ 𝓝 (g x) := by rwa [he]
  filter_upwards [h.eventually h₁,hr,continuousAt_snd.eventually_ne hn] with y hy hk hn hs'
  have h₂ : y ∈ T.onO (i,a) := ht.symm ▸ hs'
  exact ⟨hn,hxU ⟨hy,direct_norm hn,i,a,h₂,hk⟩⟩

/-- Smooth extension at each regular initial state. -/
theorem rayChart_smooth (hT : T.FiniteHorizon) (hx : x ∈ passage z (-(n:ℤ)) (n+n)) :
    ContDiffAt ℝ 1 (rayChart z n) x := by
  have hu : ‖x.2‖ = 1 := (passage_start hx).1.1
  have hn : x.2 ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  let g (y : E3 × E3) := (y.1,direct y.2)
  have he : g x = x := by simp [g,direct,hu]
  have hm : ContDiffAt ℝ 1 (fun y : E3 × E3 => ‖y.2‖) x := contDiffAt_snd.norm ℝ hn
  have hg : ContDiffAt ℝ 1 g x := contDiffAt_fst.prodMk
    ((hm.inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_snd)
  have hd : ContDiffAt ℝ 1 (shoot z (-(n:ℤ)) (n+n) ∘ g) x :=
    ContDiffAt.comp x (by rw [he]; exact (shoot_eq hT hx).2) hg
  have hw := (contDiffAt_const (c := (T.radius (z n).1)⁻¹)).smul
    (hd.fst.sub (contDiffAt_const (c := T.ctr (z n).1 (z n).2)))
  exact contDiffAt_fst.prodMk (hm.smul hw)

end Flows.Billiards3D.Section.Polygon
