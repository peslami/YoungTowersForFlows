import Flows.Billiards3D.Endpoints.Passage

/-! # A continuous inverse on every finite itinerary -/

open Set Billiard3D Real MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {z : Word T} {n : ℕ} {x y : E3 × E3}

/-- Score bound. -/
theorem Segment.score_bound {p q : States} {i : ℤ} (hp : Segment (some n) T z p)
    (hq : Segment (some n) T z q) (hi : Inside (some n) i) :
    |score p q i| ≤ 2 * ‖(p i).1 - (q i).1‖ := by
  rw [score,abs_neg,mul_comm]
  apply (abs_real_inner_le_norm _ _).trans
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  rw [(hp.outgoing _ hi).1,(hq.outgoing _ hi).1]
  norm_num

/-- A uniform estimate for the inverse in the direction variable.
The bound uses only the flight lower bound and unit speed. -/
theorem ends_direction (hT : T.FiniteHorizon) (hn : 0 < n)
    (hx : x ∈ passage z (-(n:ℤ)) (n+n)) (hy : y ∈ passage z (-(n:ℤ)) (n+n)) :
    offset T * ‖x.2-y.2‖^2 ≤ dist (ends T n x) (ends T n y) := by
  let p := record T n x
  let q := record T n y
  have hp : Segment (some n) T z p := record_segment hT hx
  have hq : Segment (some n) T z q := record_segment hT hy
  have hl : Leg (some n) (-(n:ℤ)) := by
    refine ⟨inside_left n,?_⟩
    rintro _ h
    cases h
    omega
  have hm := hp.antitone hq hl.2 (inside_right n) (by omega)
  have h₁ := hp.loss hq hl
  have h₂ := offset_le (Table.MPos_subset_M (hp.outgoing _ hl.1)) (hp.hit _ hl)
  have h₃ := offset_le (Table.MPos_subset_M (hq.outgoing _ hl.1)) (hq.hit _ hl)
  have h₄ : 4 * offset T * ‖(p (-(n:ℤ))).2-(q (-(n:ℤ))).2‖^2 ≤
      score p q (-(n:ℤ)) - score p q n :=
    (mul_le_mul_of_nonneg_right (by linarith only [h₂,h₃]) (sq_nonneg _)).trans
      (h₁.trans (sub_le_sub_left hm _))
  have h₅ := (abs_le.mp (hp.score_bound hq hl.1)).2
  have h₆ := (abs_le.mp (hp.score_bound hq (inside_right n))).1
  have h₇ := (show dist (ends T n x).1 (ends T n y).1 ≤ dist (ends T n x) (ends T n y) from
    by rw [Prod.dist_eq]; exact le_max_left _ _)
  have h₈ := (show dist (ends T n x).2 (ends T n y).2 ≤ dist (ends T n x) (ends T n y) from
    by rw [Prod.dist_eq]; exact le_max_right _ _)
  rw [dist_eq_norm] at h₇ h₈
  change ‖x.1-y.1‖ ≤ _ at h₇
  change ‖(T.F^[n+n] x).1 - (T.F^[n+n] y).1‖ ≤ _ at h₈
  simp only [p,q,record_start,record_end] at h₄ h₅ h₆
  linarith only [h₄,h₅,h₆,h₇,h₈]

/-- Ends continuous inverse. -/
theorem ends_continuous_inverse (hT : T.FiniteHorizon) (hn : 0 < n)
    {W : E3 × E3 → E3 × E3}
    (hW : ∀ x ∈ passage z (-(n:ℤ)) (n+n), W (ends T n x) = x) :
    ContinuousOn W (endRange z n) := by
  rintro _ ⟨x,hx,rfl⟩
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have hs := offset_pos hT
  refine ⟨min ε (offset T * ε^2),by positivity,?_⟩
  rintro _ ⟨y,hy,rfl⟩ he
  rw [hW _ hy,hW _ hx,Prod.dist_eq]
  refine max_lt ?_ ?_
  · have h := (lt_min_iff.mp he).1
    rw [Prod.dist_eq] at h
    exact (max_lt_iff.mp h).1
  rw [dist_eq_norm]
  have h := lt_of_mul_lt_mul_left ((ends_direction hT hn hy hx).trans_lt (lt_min_iff.mp he).2) hs.le
  nlinarith only [h,hε,norm_nonneg (y.2-x.2)]

/-- The two positions are coordinates on the finite itinerary.
The inverse is Borel on the ambient space and continuous on the image. -/
theorem ends_inverse (hT : T.FiniteHorizon) (z : Word T) (hn : 0 < n) :
    ∃ W : E3 × E3 → E3 × E3, Measurable W ∧ ContinuousOn W (endRange z n) ∧
      ∀ x ∈ passage z (-(n:ℤ)) (n+n), W (ends T n x) = x := by
  have he := (ends_continuous hT z n).measurableEmbedding (passage_measurable hT _ _ _)
    (ends_injective hT z hn)
  obtain ⟨W,hW,h⟩ := he.exists_measurable_extend
    (g := (Subtype.val : passage z (-(n:ℤ)) (n+n) → E3 × E3))
    measurable_subtype_coe (fun _ => inferInstance)
  have hi (x) (hx : x ∈ passage z (-(n:ℤ)) (n+n)) : W (ends T n x) = x :=
    congrFun h ⟨x,hx⟩
  exact ⟨W,hW,ends_continuous_inverse hT hn hi,hi⟩
end Flows.Billiards3D.Section.Polygon
