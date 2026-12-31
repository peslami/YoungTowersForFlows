import Flows.Billiards3D.Endpoints.EndSplit

/-! # The pointwise finite determinant and area formulas -/

open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {z : Word T} {n : ℕ} {q v w : E3} {x : E3 × E3}

variable {p : States} {i : ℤ} {m : ℕ}

/-- The finite Jacobian dominates the first squared length. -/
theorem Segment.jacobian_pos (hT : T.FiniteHorizon) (hp : Segment (some n) T z p)
    (hl : -(n:ℤ) ≤ i) (hr : i+m+1 ≤ n) :
    0 < FiniteSource.flight p i ^ 2 ∧
      FiniteSource.flight p i ^ 2 ≤ FiniteSource.jacobian z p i m := by
  obtain ⟨a,h⟩ := hp.approx hT (by omega)
  have hi : Leg (some n) i := ⟨inside_iff.mpr ⟨hl,by omega⟩,inside_iff.mpr ⟨by omega,by omega⟩⟩
  refine ⟨pow_pos (h.flight_pos hi) _,le_of_tendsto_of_tendsto' ((h.flight hi).pow 2)
    (h.jacobian hl hr) (fun j => ?_)⟩
  rw [jac_prod]
  exact le_mul_of_one_le_right (sq_nonneg _) (Finset.one_le_prod₀
    fun k _ => (stretch_bound _ _ k).2.1)

/-- Area and the finite determinant product.
The last incidence cosine converts area on the terminal ball
to transverse area, including segments with exterior tangencies. -/
theorem Segment.area_product (hT : T.FiniteHorizon) (hp : Segment (some (n+1)) T z p) :
    let m := n+1
    rayArea z m (p (-(m:ℤ))) =
      FiniteSource.jacobian z p (-(m:ℤ)) (m+n) / FiniteSource.cosine T p m := by
  intro m
  obtain ⟨a,h⟩ := hp.approx hT (Nat.succ_pos _)
  have hl := h.state _ (inside_left m)
  have ht := (rayArea_regular hT (Nat.succ_pos _) hp.passage_mem).2
  have hu := h.jacobian (i := -(m:ℤ)) (m := m+n) le_rfl (by omega)
  refine tendsto_nhds_unique (ht.tendsto.comp hl) ?_
  exact (hu.div (h.cosine (inside_right m)) (h.cosine_pos (inside_right m)).ne').congr
    (fun j => (Matches.rayArea_eq hT (h.same j)).symm)

/-- Flux density for every finite segment.
The same inverse and the same continuous positive density serve
the pointwise formula and every nonnegative Borel integral. -/
theorem endpoint_product (hT : T.FiniteHorizon) (z : Word T) (n : ℕ) :
    let m := n+1
    ∃ W D, FiniteCoordinates z n W D ∧
      InvOn W (endpointChart z m) (finiteWindow z m) (endRange z m) ∧
      ContDiffOn ℝ 1 W (endRange z m) ∧ ContinuousOn D (endRange z m) ∧
      (∀ y ∈ endRange z m, 0 < D y) ∧
      ∀ p, Segment (some m) T z p →
        D ((p (-(m:ℤ))).1,(p m).1) = FiniteSource.cosine T p (-(m:ℤ)) *
          FiniteSource.cosine T p m / FiniteSource.jacobian z p (-(m:ℤ)) (m+n) := by
  intro m
  obtain ⟨W,D,h,h₁,h₂,h₃,h₄,h₅⟩ := endpoint_density hT z n
  refine ⟨W,D,h,h₁,h₂,h₃,h₄,fun p hp => ?_⟩
  rw [h₅ p hp,rayDensity,Segment.area_product hT hp,div_div_eq_mul_div]
  have he := Table.nrm_eq (hp.sphere _ (inside_left m))
  unfold FiniteSource.cosine
  rw [he]
  rfl

end Flows.Billiards3D.Section.Polygon
