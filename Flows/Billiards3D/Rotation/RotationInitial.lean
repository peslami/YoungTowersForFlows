import Flows.Billiards3D.Rotation.RotationPerimeter
import Flows.Billiards3D.Rotation.RotationSharp

/-! # Ready initial pairs with normalized area on the original plane disk -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

namespace Surface

variable {P : Params} {q p : E2 → E3} {z u v y : E2} {d L r : ℝ}
  {O : E3 ≃ₗᵢ[ℝ] E3} (a : Surface P q p z d L) (ho : O e3 = p z)
include a ho
variable {T : Table} {C K : ℝ}

/-- Boundary cost including the density trace. -/
theorem patch_boundary (hc : 0 < C) (hb : ∀ x ∈ ball z d, ‖fderiv ℝ q x‖ ≤ C)
    (hr : 0 < r) (hd : r < d) {A B H : ℝ} (hB : 0 < B)
    (w : Weight (coord O q z '' ball z d) (jac (backCoord O q z d)) A B H)
    (hp : P.IsGenStdPair (patch O q z d r)) :
    (patch O q z d r).bdry ≤ B*C*boundaryFactor/r := by
  let m := patch O q z d r
  let V := volume.real (ball z r)
  have hv : 0 < V := by unfold V; rw [volume_real_ball z hr]; positivity
  have hs : m.D ⊆ coord O q z '' ball z d := image_mono (ball_subset_ball hd.le)
  have h (x) (hx : x ∈ frontier m.D) : m.ρbar x ≤ B/V := by
    have hu := frontier_subset_closure hx
    have : (𝓝[m.D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hu
    refine le_of_tendsto_of_tendsto (hp.tendsto_ρbar hu) tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact div_le_div_of_nonneg_right (w.upper y (hs hy)) hv.le
  let μ := Measure.hausdorffMeasure 1 (X := E2)
  change (∫ x in frontier m.D, m.ρbar x ∂μ) ≤ _
  have ht : μ (frontier m.D) < ⊤ := (a.good_disk ho hr hd).2.1.length_lt_top
  refine (setIntegral_mono_on (hp.integrableOn_ρbar hp.isCurve_frontier)
    (integrableOn_const ht.ne) isClosed_frontier.measurableSet h).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (a.perimeter ho hc hb hr hd)
    (by positivity : 0 ≤ B/V)).trans ?_
  unfold V boundaryFactor
  rw [volume_real_ball z hr]
  exact le_of_eq (by field_simp)

/-- Initial pair for an exact plane disk.
A larger round graph controls the curvature. Only the exact image
of the plane disk carries the normalized density. -/
theorem plane_pair (hc : 0 < C) (hb : ∀ x ∈ ball z d, ‖fderiv ℝ q x‖ ≤ C)
    (hr : 0 < r) (hd : r < d) (he : C*r ≤ L*d/4) (hs : C*r ≤ P.δ/4)
    {A B H : ℝ} (ha : 0 < A) (hB : 0 < B) (hh : 0 ≤ H)
    (w : Weight (coord O q z '' ball z d) (jac (backCoord O q z d)) A B H)
    (hw : H*(2*(C*r))^(1-P.γ) ≤ P.c*A)
    (hk : 0 ≤ K) (hl : Lip K (disk O q z d (C*r)))
    (hz : upper P+K*(4*(C*r))^(1-P.γ) ≤ P.Z)
    (hfree : ∀ u ∈ ball z d, Clear T P (q u,p u)) :
    let m := patch O q z d r
    P.IsInitialPairOf T m ∧ T.IsReady P.toTableConst m.toStdGraph ∧
      Lip K m ∧ m.bdry ≤ B*C*boundaryFactor/r ∧
      (∀ u ∈ ball z r, coord O q z u ∈ m.D ∧ m.phase (coord O q z u) = (q u,p u)) ∧
      ∀ f : E2 → ℝ, (∫ y in m.D, m.ρ y * f (backCoord O q z d y)) =
        (∫ u in ball z r, f u) / volume.real (ball z r) := by
  intro m
  let n := disk O q z d (C*r)
  have sub : m.D ⊆ n.D := a.image_bound hc hb hd
  have hR := mul_pos hc hr
  obtain ⟨hn,hready,_,_⟩ := a.initial_pair ho hR he hs hfree (a.holder_sharp ho hR he hk hl hz)
  have hg : P.IsGraph P.aplus n.toStdGraph := hn.graph
  obtain ⟨h₁,h₂,h₃⟩ := a.good_disk ho hr hd
  have h₀ : 0 ∈ m.D := ⟨z,mem_ball_self hr,by simp [coord]⟩
  have hs' : m.leaf ⊆ n.leaf := fun _ ⟨x,hx,h⟩ => ⟨x,sub hx,h⟩
  have hm : P.IsGraph P.aplus m.toStdGraph := by
    obtain ⟨e,hδ,hg'⟩ := hg.dist_lt'
    refine ⟨h₂,h₁,h₃,h₀,fun x hx => hg.contDiff x (closure_mono sub hx),hg.G_zero,
      hg.grad_zero,⟨e,hδ,fun x hx => hg' x (sub hx)⟩,?_,
      fun _ hx _ hy => hg.cone.1 _ (hs' hx) _ (hs' hy),
      fun _ hx _ hy => hg.cone.2 _ (hs' hx) _ (hs' hy)⟩
    obtain ⟨c,b,hc',hb',hcb,hc₁,hb₁⟩ := (StdGraph.holderNorm_le_iff P.Z_pos.le).mp hg.holder_B
    exact (StdGraph.holderNorm_le_iff P.Z_pos.le).mpr ⟨c,b,hc',hb',hcb,fun _ hx => hc₁ _ (sub hx),
      fun _ hx _ hy => hb₁ _ (sub hx) _ (sub hy)⟩
  have hp : P.IsInitialPairOf T m :=
    ⟨⟨hm,a.density ho hr hd w ha hh hw sub⟩,fun _ hx => hn.inConfig _ (sub hx)⟩
  refine ⟨hp,⟨fun _ hx => hready.not_colNow _ (sub hx),fun _ hx => hready.past _ (sub hx),
    fun _ hx => hready.future _ (sub hx)⟩,fun _ hx _ hy => hl _ (sub hx) _ (sub hy),
    a.patch_boundary ho hc hb hr hd hB w hp.isStdPairOf.isGen.toIsGenStdPair,?_,
    a.normalized_plane ho hd⟩
  intro u hu
  have hu' := ball_subset_ball hd.le hu
  refine ⟨mem_image_of_mem _ hu,?_⟩
  exact (a.chart_phase (r := r) ho (mem_image_of_mem _ hu')).trans (by rw [a.back ho hu'])

end Surface

end Flows.Billiards3D.Front.Rotation
