import Flows.Billiards3D.Endpoints.EndOpen
import Flows.Billiards3D.Endpoints.EndpointChart

/-! # Smooth recovery of the first collision from the section -/

open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {z : Word T} {n : ℕ} {q v w : E3} {x : E3 × E3}

/-- Backward iteration in fixed obstacle labels.
At each endpoint of a reversed flight use reflection in the prescribed
normal before reversing the velocity. -/
def reverseAt (a : Label T) (x : E3 × E3) :=
  let u := wallNormal (T.ctr a.1 a.2) (T.radius a.1) x.1
  (x.1,(2 * ⟪x.2,u⟫) • u - x.2)

/-- Rewind. -/
def rewind (z : Word T) (i : ℤ) : ℕ → (E3 × E3) → E3 × E3
  | 0 => id
  | k+1 => reverseAt (z i) ∘ shot (z i) ∘ reverseAt (z (i+1)) ∘ rewind z (i+1) k

/-- Reverse at eq. -/
theorem reverseAt_eq {a : Label T} (hx : x ∈ T.onO a) : reverseAt a x = T.star x := by
  unfold reverseAt Table.star wallNormal
  rw [Table.nrm_eq (i := a.1) (w := a.2) (q := x.1) hx]

/-- Reverse at smooth. -/
theorem reverseAt_smooth (a : Label T) : ContDiff ℝ 1 (reverseAt a) := by
  have hu : ContDiff ℝ 1 (fun y : E3 × E3 =>
      wallNormal (T.ctr a.1 a.2) (T.radius a.1) y.1) := by
    unfold wallNormal
    fun_prop
  have hi := (contDiff_const (c := (2:ℝ))).mul (contDiff_snd.inner ℝ hu)
  exact contDiff_fst.prodMk ((hi.smul hu).sub contDiff_snd)

/-- Backward iteration along the finite itinerary.
The first collision is recovered by a map smooth near the final
state of the prescribed segment. -/
theorem rewind_eq (hT : T.FiniteHorizon) {i : ℤ} (hx : x ∈ passage z i n) :
    rewind z i n (T.F^[n] x) = x ∧
      ContDiffAt ℝ 1 (rewind z i n) (T.F^[n] x) := by
  induction n generalizing i x with
  | zero => exact ⟨rfl,contDiffAt_id⟩
  | succ n ih =>
    rw [passage,mem_ofPred_eq] at hx
    obtain ⟨h₁,h₂⟩ := ih hx.2.2.2
    have he := reverseAt_eq (passage_start hx.2.2.2).2
    have hg := (Table.F_star_F hx.1 (strict_hit hT hx.1)).2.2
    have hr : T.F (T.star (T.F x)) ∈ T.onO (z i) := by
      rw [hg]
      exact hx.2.1
    have hm := Table.star_mem_MPos (strict_step hT hx.1)
    have hs := shot_eq hT hm hr
    rw [Function.iterate_succ_apply,rewind]
    constructor
    · simp only [Function.comp_apply,h₁,he,hs]
      rw [reverseAt_eq hr,hg]
      exact Table.star_star (Table.MPos_subset_M hx.1)
    apply ContDiffAt.comp _ (reverseAt_smooth _).contDiffAt
    apply ContDiffAt.comp
    · rw [Function.comp_apply,h₁,he]
      exact shot_smooth hT hm hr
    exact ContDiffAt.comp _ (reverseAt_smooth _).contDiffAt h₂

/-- The two positions as smooth section coordinates. -/
theorem chart_smooth (hT : T.FiniteHorizon) (z : Word T) (n : ℕ) :
    ContDiffOn ℝ 1 (endpointChart z n) (finiteWindow z n) := by
  let H := rewind z (-(n:ℤ)) n ∘ unroll z
  let F (y : E3 × E3) := ((H y).1,(shoot z (-(n:ℤ)) (n+n) (H y)).1)
  have hr {u} (hu : u ∈ passage z (-(n:ℤ)) (n+n)) : H (mid z n u) = u := by
    unfold H
    rw [Function.comp_apply,mid,unroll_periodic]
    exact (rewind_eq hT (passage_shorten hu (Nat.le_add_right n n))).1
  have he : EqOn F (endpointChart z n) (finiteWindow z n) := by
    rw [finiteWindow_eq hT]
    rintro _ ⟨u,hu,rfl⟩
    simp only [F,hr hu,(shoot_eq hT hu).1,chart_mid hT hu,ends]
  apply ContDiffOn.congr _ he.symm
  rw [finiteWindow_eq hT]
  rintro _ ⟨u,hu,rfl⟩
  have hb : ContDiffAt ℝ 1 (unroll z) (mid z n u) := by
    unfold unroll tshift flow0
    fun_prop
  have hc : ContDiffAt ℝ 1 H (mid z n u) := by
    refine ContDiffAt.comp _ ?_ hb
    rw [mid,unroll_periodic]
    exact (rewind_eq hT (passage_shorten hu (Nat.le_add_right n n))).2
  have hd : ContDiffAt ℝ 1 (shoot z (-(n:ℤ)) (n+n) ∘ H) (mid z n u) :=
    ContDiffAt.comp _ (by rw [hr hu]; exact (shoot_eq hT hu).2) hc
  exact (hc.fst.prodMk hd.fst).contDiffWithinAt

end Flows.Billiards3D.Section.Polygon
