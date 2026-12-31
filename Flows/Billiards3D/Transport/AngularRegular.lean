import Mathlib.Analysis.Calculus.Rademacher
import Flows.Billiards3D.Transport.AngularOutgoing

/-! # Lipschitz incoming fronts and the exceptional set for the derivative -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular


open scoped NNReal
open Reflection

variable {P : Params} {o : E3} {r : ℝ} {x : E3 × E3} {K : End3}

/-- Data as a function of state and curvature. -/
def fromState (P : Params) (o : E3) (r : ℝ) (z : (E3 × E3) × End3) : State :=
  ((colNormal o r z.1,z.1.2,colTime o r z.1,P.sf),z.2)

/-- Smooth dependence at a transverse collision. -/
theorem smooth_at (j : Hit o r x) (hr : 0 < r) (hi : ⟪x.2,j.normal⟫ < 0)
    (hx : ray P j K ∈ domain P) :
    ContDiffAt ℝ 1 (coefficient r⁻¹ ∘ fromState P o r) (x,K) := by
  obtain ⟨hd,hp⟩ := j.colDisc_pos hr hi
  have he : fromState P o r (x,K) = ray P j K := by
    unfold fromState ray Hit.normal Hit.point colNormal colPoint
    rw [j.τ_eq_colTime hr hp]
  have ht := contDiffAt_colTime hd hp
  have hn : ContDiffAt ℝ 1 (colNormal o r) x :=
    (contDiffAt_const (c := r⁻¹)).smul ((contDiffAt_fst.add (ht.smul contDiffAt_snd)).sub (contDiffAt_const (c := o)))
  apply ContDiffAt.comp
  · rw [he]
    exact (smooth_coefficient (inv_pos.mpr hr) hx).of_le (by simp)
  · have h : ContDiffAt ℝ 1 (fun z : (E3 × E3) × End3 => z.1) (x,K) := contDiffAt_fst
    have hk : ContDiffAt ℝ 1 (fun z : (E3 × E3) × End3 => z.2) (x,K) := contDiffAt_snd
    exact ((hn.comp (x,K) h).prodMk
      (h.snd.prodMk ((ht.comp (x,K) h).prodMk (contDiffAt_const (c := P.sf))))).prodMk hk

variable {D : Set E2} {q p : E2 → E3} {B : E2 → End3} {L : ℝ≥0}

set_option maxHeartbeats 550000 in
/-- Local Lipschitz continuity on a regular branch. -/
theorem local_bound (hD : IsOpen D) (hq : LipschitzOnWith L q D)
    (hp : LipschitzOnWith L p D) (hb : LipschitzOnWith L B D)
    {u : E2} (hu : u ∈ D) (j : Hit o r (q u,p u))
    (hr : 0 < r) (hi : ⟪p u,j.normal⟫ < 0) (hx : ray P j (B u) ∈ domain P) :
    ∃ A : ℝ≥0, ∃ S ∈ 𝓝 u, LipschitzOnWith A (coefficient r⁻¹ ∘ incoming q p B o r P.sf) S := by
  obtain ⟨A,S,hs,ha⟩ := (smooth_at j hr hi hx).exists_lipschitzOnWith
  let f := fun v => ((q v,p v),B v)
  have hf : LipschitzOnWith (max (max L L) L) f D := (hq.prodMk hp).prodMk hb
  have hd := hD.mem_nhds hu
  have hm : f ⁻¹' S ∈ 𝓝 u := (hf.continuousOn u hu).continuousAt hd |>.preimage_mem_nhds hs
  have hmap : MapsTo f (D ∩ f ⁻¹' S) S := fun _ h => h.2
  have h := ha.comp (hf.mono inter_subset_left) hmap
  change ∃ A : ℝ≥0, ∃ t ∈ 𝓝 u, LipschitzOnWith A ((coefficient r⁻¹ ∘ fromState P o r) ∘ f) t
  exact ⟨_,D ∩ f ⁻¹' S,inter_mem hd hm,h⟩

/-- A single exceptional set on the incoming chart.
At every point outside it the estimate holds simultaneously for all
centers, including every lattice translate of an obstacle. -/
theorem tangent_ae (P : Params) (hr : 0 < r) (L : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Set E2) (q p : E2 → E3) (B : E2 → End3),
      IsOpen D → LipschitzOnWith L q D → LipschitzOnWith L p D → LipschitzOnWith L B D →
      ∀ᵐ u ∂volume, u ∈ D → ∀ (o : E3) (j : Hit o r (q u,p u)),
      ⟪p u,j.normal⟫ < 0 → ‖p u‖ = 1 → j.τ ∈ Icc P.sf P.τmax →
      ‖B u‖ ≤ P.Z → (∀ v, 0 ≤ ⟪v,B u v⟫) →
      let b := coefficient r⁻¹ ∘ incoming q p B o r P.sf
      (∀ w, b u w = tangent r⁻¹ j.normal (p u) j.τ P.sf (B u) w) ∧
        DifferentiableAt ℝ b u ∧ ‖fderiv ℝ b u‖ ≤ C / (-⟪p u,j.normal⟫) := by
  obtain ⟨C,hC,h⟩ := tangent_bound P hr L L.coe_nonneg
  refine ⟨C,hC,?_⟩
  intro D q p B hd hq hp hb
  filter_upwards [hq.ae_differentiableWithinAt_of_mem (μ := volume),
    hp.ae_differentiableWithinAt_of_mem (μ := volume),
    hb.ae_differentiableWithinAt_of_mem (μ := volume)] with u dq dp db
  intro hu o j hi hv ht hk hK
  have hs := hd.mem_nhds hu
  exact h q p B o u j hi hv ht hk hK ((dq hu).differentiableAt hs)
    ((dp hu).differentiableAt hs) ((db hu).differentiableAt hs)
    (norm_fderiv_le_of_lipschitzOn ℝ hs hq) (norm_fderiv_le_of_lipschitzOn ℝ hs hp)
    (norm_fderiv_le_of_lipschitzOn ℝ hs hb)

end Flows.Billiards3D.Front.Angular
