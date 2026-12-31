module

public import Flows.Framework.Criteria.UniformNonintegrabilitySize

/-! # Bounded distortion and interval diameters -/

@[expose] public section
open Set Filter Function Topology
namespace Flows.Framework.IntervalBranches
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {D : IntervalBranches ι} {u : X → ℝ} {width : List ι → ℝ} {L : ℝ}

/-- Bounded distortion. A common ratio bound
compares absolute derivatives of each inverse composition. -/
def Distortion (D : IntervalBranches ι) (L : ℝ) : Prop :=
  ∀ a n, ∀ x ∈ D.I, ∀ z ∈ D.I, |D.speed a n x| ≤ L * |D.speed a n z|

/-- Normalized diameters. No endpoint of
the interval has to belong to the domain. -/
structure Diameters (T : YoungStructure ψ X Y ι) (u : X → ℝ) (width : List ι → ℝ) : Prop where
  unit : width [] = 1
  diameter : ∀ w, IsLUB {a | ∃ x z, |u (T.B.back w x) - u (T.B.back w z)| = a} (width w)

namespace Presents
variable (h : D.Presents T u)
include h

/-- Secant of an inverse word. A single derivative
gives the exact absolute difference for a pair of arguments. -/
theorem secant (a : ℕ → ι) (n : ℕ) (x z : X) :
    ∃ s ∈ D.I, |u (T.B.back (pastWord a n) x) - u (T.B.back (pastWord a n) z)| =
      |D.speed a n s| * |u x-u z| := by
  rw [← h.point_eq,← h.point_eq]
  have aux (p q : ℝ) (hp : p ∈ D.I) (hq : q ∈ D.I) (he : p < q) :
      ∃ s ∈ D.I, |D.point a n q - D.point a n p| = |D.speed a n s| * |q-p| := by
    have hi := D.convex.ordConnected.out hp hq
    obtain ⟨s,hs,hd⟩ := exists_hasDerivAt_eq_slope (D.point a n) (D.speed a n) he
      (fun t ht => ((D.point_deriv a n t (hi ht)).continuousWithinAt).mono hi)
      (fun t ht => (D.point_deriv a n t (hi (Ioo_subset_Icc_self ht))).hasDerivAt
        (mem_of_superset (isOpen_Ioo.mem_nhds ht) (Ioo_subset_Icc_self.trans hi)))
    exact ⟨s,hi (Ioo_subset_Icc_self hs),by rw [← abs_mul,
      (eq_div_iff (sub_ne_zero.mpr he.ne')).mp hd]⟩
  rcases lt_trichotomy (u x) (u z) with ht | ht | ht
  · rw [abs_sub_comm,abs_sub_comm (u x)]
    exact aux _ _ (h.inside x) (h.inside z) ht
  · exact ⟨u x,h.inside x,by simp [ht]⟩
  exact aux _ _ (h.inside z) (h.inside x) ht

/-- Two-sided comparison on every cylinder.
Apply distortion to the secants and take the least upper bound
separately in the image and in the original interval. -/
theorem compare (hd : D.Distortion L) (hl : 0 < L) (hw : Diameters T u width)
    (w : List ι) (x z : X) :
    L⁻¹ * width w * |u x-u z| ≤ |u (T.B.back w x) - u (T.B.back w z)| ∧
    |u (T.B.back w x) - u (T.B.back w z)| ≤ L * width w * |u x-u z| := by
  let _ := T.alphabet
  let a (j : ℕ) := if h : j < w.length then w.get ⟨j,h⟩ else Classical.arbitrary ι
  have ha : pastWord a w.length = w := by
    unfold pastWord
    refine Eq.trans (congrArg List.ofFn ?_) (List.ofFn_get w)
    funext i
    simp [a,i.isLt]
  have hs (p q : X) := h.secant a w.length p q
  simp only [ha] at hs
  obtain ⟨s,hsi,he⟩ := hs x z
  rw [he]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [inv_mul_le_iff₀ hl]
    apply (hw.diameter w).2
    rintro _ ⟨p,q,rfl⟩
    obtain ⟨t,hti,ht⟩ := hs p q
    rw [ht]
    exact (mul_le_of_le_one_right (abs_nonneg _) (D.unit _ (h.inside p) _ (h.inside q))).trans
      (hd a _ t hti s hsi)
  · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    by_cases hz : |D.speed a w.length s| = 0
    · rw [hz]
      exact mul_nonneg hl.le ((abs_nonneg _).trans ((hw.diameter w).1 ⟨x,z,rfl⟩))
    have hp := lt_of_le_of_ne' (abs_nonneg _) hz
    rw [← one_le_div hp,← hw.unit]
    apply (hw.diameter []).2
    rintro _ ⟨p,q,rfl⟩
    change |u p-u q| ≤ _
    obtain ⟨t,hti,ht⟩ := hs p q
    rw [le_div_iff₀ hp,mul_comm]
    refine (mul_le_mul_of_nonneg_right (hd a _ s hsi t hti) (abs_nonneg _)).trans ?_
    rw [mul_assoc,← ht]
    exact mul_le_mul_of_nonneg_left ((hw.diameter w).1 ⟨p,q,rfl⟩) hl.le

end Presents
end
end Flows.Framework.IntervalBranches
