import Flows.Billiards3D.Endpoints.RaySource

/-! # Continuous density on all finite segments -/

open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {z : Word T} {n : ℕ} {q v w : E3} {x : E3 × E3}

/-- Flux per unit of product area.
The cell normalization remains outside the integral. -/
def rayDensity (z : Word T) (n : ℕ) (x : E3 × E3) :=
  ⟪x.2,wallNormal (T.ctr (z (-(n:ℤ))).1 (z (-(n:ℤ))).2)
    (T.radius (z (-(n:ℤ))).1) x.1⟫ / rayArea z n x

/-- Positivity and continuity of the density. -/
theorem rayDensity_regular (hT : T.FiniteHorizon) (hn : 0 < n)
    (hx : x ∈ passage z (-(n:ℤ)) (n+n)) :
    0 < rayDensity z n x ∧ ContinuousAt (rayDensity z n) x := by
  obtain ⟨hp,hc⟩ := rayArea_regular hT hn hx
  obtain ⟨⟨_,i,a,hs,hv⟩,hb⟩ := passage_start hx
  have ht : (i,a) = z (-(n:ℤ)) := Table.onO_unique (x := x) hs hb
  let c := T.ctr (z (-(n:ℤ))).1 (z (-(n:ℤ))).2
  let r := T.radius (z (-(n:ℤ))).1
  have h : ContinuousAt (fun y : E3 × E3 => wallNormal c r y.1) x :=
    (continuousAt_const (y := r⁻¹)).smul (continuousAt_fst.sub (continuousAt_const (y := c)))
  have h₁ := (continuousAt_snd.inner (𝕜 := ℝ) h).div hc hp.ne'
  refine ⟨div_pos ?_ hp,h₁⟩
  rw [← ht,wallNormal,real_inner_smul_right]
  exact mul_pos (inv_pos.mpr (T.radius_pos _)) hv

/-- The finite density equals the point source formula. -/
theorem Matches.rayDensity_eq (hT : T.FiniteHorizon)
    {u : Orbit T} (h : Matches z (n+1) u) :
    let m := n + 1
    rayDensity z m (u.col (-(m:ℤ))) =
      u.cosine (-(m:ℤ)) * u.cosine m / jac u (-(m:ℤ)) (m+n) := by
  intro m
  rw [rayDensity,Matches.rayArea_eq hT h,← h _ (inside_left m),div_div_eq_mul_div]
  rfl

/-- Continuous product area density on the whole range.
The density is given by the finite angle and area data at each
segment, including those with exterior tangencies. -/
theorem endpoint_density (hT : T.FiniteHorizon) (z : Word T) (n : ℕ) :
    let m := n+1
    ∃ W D, FiniteCoordinates z n W D ∧
      InvOn W (endpointChart z m) (finiteWindow z m) (endRange z m) ∧
      ContDiffOn ℝ 1 W (endRange z m) ∧ ContinuousOn D (endRange z m) ∧
      (∀ y ∈ endRange z m, 0 < D y) ∧
      ∀ p, Segment (some m) T z p →
        D ((p (-(m:ℤ))).1,(p m).1) = rayDensity z m (p (-(m:ℤ))) := by
  intro m
  have hn : 0 < m := Nat.succ_pos n
  obtain ⟨_,_,_,_,W,D,H,hi,hs⟩ := endpoint_coordinates hT z n
  obtain ⟨hW,_,hc,hp,hw,hf⟩ := H
  obtain ⟨V,_,hV,hv⟩ := ends_inverse hT z hn
  have hr := endRange_measurable hT z hn
  let G := rayDensity z m ∘ V
  let A := (endRange z m).indicator G
  have ha : EqOn A G (endRange z m) := fun _ hx => indicator_of_mem hx G
  have hm : MapsTo V (endRange z m) (passage z (-(m:ℤ)) (m+m)) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [hv _ hx]
    exact hx
  have hg : ContinuousOn G (endRange z m) :=
    fun _ hy => (rayDensity_regular hT hn (hm hy)).2.comp_continuousWithinAt (hV _ hy)
  have hb : Measurable A := by
    classical
    convert hg.measurable_piecewise (g := fun _ => 0) continuousOn_const hr using 1
    ext1 x
    by_cases hx : x ∈ endRange z m <;> simp [A,hx]
  have he (p) (h : Segment (some m) T z p) :
      A ((p (-(m:ℤ))).1,(p m).1) = rayDensity z m (p (-(m:ℤ))) := by
    have ht := h.record_eq hT (inside_right m)
    rw [record_end] at ht
    have hh := hv _ h.passage_mem
    rw [ends,ht] at hh
    have hy : ((p (-(m:ℤ))).1,(p m).1) ∈ endRange z m := by
      rw [endRange_eq hT]
      exact ⟨_,h,rfl⟩
    rw [ha hy]
    unfold G
    rw [Function.comp_apply,hh]
  have hu (u) (h : Matches z m u) : A (positionPair u m) = D (positionPair u m) := by
    have h₁ : A (positionPair u m) = rayDensity z m (u.col (-(m:ℤ))) := he _ h.segment
    rw [h₁,Matches.rayDensity_eq hT h,hw _ h]
    simp only [Nat.cast_succ]
  refine ⟨W,A,⟨hW,hb,hc,hp,fun u h => (hu u h).trans (hw u h),?_⟩,hi,hs,
    hg.congr ha,fun y hy => by rw [ha hy]; exact (rayDensity_regular hT hn (hm hy)).1,he⟩
  intro f hfm
  rw [hf f hfm]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hr,ae_restrict_of_ae
    (endRange_ae hT hn (realized_measurable hT) (ae_orbit hT) z)] with y hy hy'
  obtain ⟨u,h,rfl⟩ := (show ∃ u, Matches z m u ∧ positionPair u m = y from hy'.mp hy)
  exact congrArg (fun a => ENNReal.ofReal a * f (W (positionPair u m))) (hu u h).symm

end Flows.Billiards3D.Section.Polygon
