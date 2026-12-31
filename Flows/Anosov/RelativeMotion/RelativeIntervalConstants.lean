module

public import Flows.Anosov.RelativeMotion.RelativeVerticalBound

/-! # Common constants for the interval estimates -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {n : ℕ} {P : Parameters A} {R : Slice U n P.r}
    {S : Itinerary A n} {x y a b z v G l : ℝ} {J : Set ℝ}

/-- Initial disk inclusion.
Use the realized labels at time zero. -/
theorem full_start (h : R.Tracks P.s S) (hx : x ∈ R.I) (hy : y ∈ R.J) :
    (x,y) ∈ full U := by
  have hh := full_coord h (Nat.zero_le n) hx hy
  rw [h.1] at hh
  exact hh

/-- Horizontal coefficient estimate.
Apply the uniform modulus to the initial labels. -/
theorem Parameters.horizontal_bound (P : Parameters A) {R : Slice U n P.r}
    (h : R.Tracks P.s S) (hab : uIcc a b ⊆ R.I) (hJ : J ⊆ R.J) :
    ∀ u ∈ uIcc a b, ∀ y ∈ J, ∀ z ∈ J,
      |horizontal U u y - horizontal U u z| ≤ P.C * |z-y|^P.α := by
  have hU := h.2.1 0 (Nat.zero_le _)
  rw [h.1] at hU
  intro u hu y hy z hz
  have hb := (P.signed _ hU _ (full_start (P := P) h (hab hu) (hJ hy)) _
    (full_start (P := P) h (hab hu) (hJ hz))).1
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq,abs_sub_comm y] at hb
  exact hb

/-- Common constant.
Collect the horizontal and vertical bounds after projection. -/
def Parameters.common (P : Parameters A) (G l : ℝ) :=
  (1+exp P.D / exp (-P.D)) * (P.C * P.scale l + 4*P.sumBound G l)

/-- Positivity of the constant.
Use the fixed lower bound for terminal width. -/
theorem Parameters.common_pos (P : Parameters A) (G : ℝ) (hl : 0 < l) :
    0 < P.common G l := by
  have := P.constant
  have := P.sumBound_pos G hl
  unfold common scale
  positivity

/-- Horizontal and vertical combination.
Include one extra term for the horizontal error. -/
theorem Parameters.combine (P : Parameters A) (G : ℝ) (hl : 0 < l)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hh : |b-a| ≤ P.scale l * t) :
    let K := P.C*|b-a| + 4*(P.sumBound G l * t * s)
    K ≤ P.common G l * t * (1+s) ∧
    (1+exp P.D/exp (-P.D))*K ≤ P.common G l * t * (1+s) := by
  intro K
  have hc := P.constant
  have hb := P.sumBound_pos G hl
  have hw : 0 ≤ P.scale l := by unfold scale; positivity
  have h : K ≤ (P.C * P.scale l + 4*P.sumBound G l) * t * (1+s) := by
    unfold K
    linarith only [mul_le_mul_of_nonneg_left hh hc.le,
      show 0 ≤ P.C * P.scale l * t * s by positivity,show 0 ≤ P.sumBound G l * t by positivity]
  have hp := mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ 1+exp P.D/exp (-P.D))
  have hs' : (1+exp P.D/exp (-P.D))*K ≤ P.common G l * t * (1+s) :=
    hp.trans_eq (by unfold common; ring)
  exact ⟨(le_mul_of_one_le_left (show 0 ≤ K by unfold K; positivity)
    (le_add_of_nonneg_right (by positivity))).trans hs',hs'⟩

end Flows.Anosov.Relative
