import Flows.Billiards3D.Transport.TransportLeaf

/-! # Contraction of the section state and curvature in the disk atlas -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk

variable {T : Table} {P : Params} {K : ℝ}

/-- Intermediate section coordinates.
The time of the descendant depends on the chart, but its projection
to the section is the state at the same collision index. -/
theorem Leaf.position {D : Disk} {l M C : ℝ} {k : ℕ} {m : StdPair}
    {ψ : E2 → E2} (h : D.Leaf l k K M C m ψ) {u} (hu : u ∈ m.D) :
    D.pos k (ψ u,l) = D.T.xf D.P.sf m.toStdGraph u := by
  obtain ⟨t,ht⟩ := h.time
  exact congrArg Prod.fst (ht u hu)

/-- Contraction of intermediate states and curvatures.
The chart at the earlier index need only contain the indicated part
of the final chart. The constant is independent of both indices. -/
theorem intermediate_bounds (ha : T.Adm P) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {D : Disk}, D.T = T → D.P = P →
      ∀ {l M C : ℝ} {k i : ℕ} {m m' : StdPair} {ψ φ : E2 → E2} {U : Set E2},
      D.Leaf l k K M C m ψ → 1 ≤ i → i ≤ k → D.Leaf l i K M C m' φ →
      U ⊆ m.D → ψ '' U ⊆ φ '' m'.D →
      (∀ u ∈ U, DifferentiableAt ℝ (D.sectionMap i l) (ψ u)) →
      ∀ u ∈ U, ∀ v ∈ U,
        ‖D.pos i (ψ u,l)-D.pos i (ψ v,l)‖ ≤ B*(D.P.νs D.P.a^(k-i)*‖u-v‖) ∧
        ‖D.K i (ψ u,l)-D.K i (ψ v,l)‖ ≤ B*(D.P.νs D.P.a^(k-i)*‖u-v‖) := by
  obtain ⟨N,hN,hb⟩ := sectionK_lip ha hK
  obtain ⟨L,hl⟩ := charts ha
  have hL := zero_le_one.trans hl.one
  have hF := zero_le_one.trans P.one_le_Kf
  refine ⟨max 1 (N*L)*(2*P.Kf),by positivity,?_⟩
  rintro D rfl rfl l M C k i m m' ψ φ U h hi hik g hsub him hf u hu v hv
  have hν := D.P.νs_pos D.P.a_pos
  have hd : ‖D.pos i (ψ u,l)-D.pos i (ψ v,l)‖ ≤
      2*D.P.Kf*(D.P.νs D.P.a^(k-i)*‖u-v‖) := by
    refine (h.inverse i hi hik u (hsub hu) v (hsub hv)).trans ?_
    refine (mul_le_mul_of_nonneg_left
      ((h.pair.std.isGen.graph.smallLeaf D.P.a_pos.le).norm_pos_sub_le (hsub hv) (hsub hu))
      (by positivity : 0 ≤ D.P.Kf*D.P.νs D.P.a^(k-i))).trans_eq ?_
    ring
  rw [mul_assoc (max _ _)]
  refine ⟨hd.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _)),?_⟩
  obtain ⟨x,hx,ex⟩ := him (mem_image_of_mem ψ hu)
  obtain ⟨y,hy,ey⟩ := him (mem_image_of_mem ψ hv)
  have hx' := hf u hu
  have hy' := hf v hv
  rw [← ex] at hx'
  rw [← ey] at hy'
  rw [← ex,← ey,g.position hx,g.position hy] at hd
  rw [← ex,← ey,(g.recovery ha hx hx').2.2.2,(g.recovery ha hy hy').2.2.2]
  have he := (hl.bounds m' g.pair x hx y hy).2.1
  refine (hb m' g.pair g.curvature x hx y hy).trans
    ((mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hd hL)) hN).trans ?_)
  rw [← mul_assoc N L]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Flows.Billiards3D.Front.Rotation.Transport.Disk
