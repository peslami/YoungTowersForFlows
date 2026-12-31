module

public import Flows.Anosov.Scales.ScalesMaximumTime
public import Flows.Anosov.RelativeMotion.RelativeTestLimit

/-! # Localization of a nonzero test -/

@[expose] public section
open Set MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Relative
variable {w : ℝ → ℝ} {L : ℝ → ℝ → ℝ} {J : Set ℝ} {D a b ε : ℝ}

/-- Detection on an interval.
Require two positive subintervals with distinct normalized values. -/
def Detects (w : ℝ → ℝ) (L : ℝ → ℝ → ℝ) (I : Set ℝ) :=
  ∃ c ∈ I, ∃ d ∈ I, c < d ∧ ∃ u ∈ I, ∃ t ∈ I, u < t ∧ test w L c d u t ≠ 0

/-- Shrinking.
Use two overlapping intervals of three quarters the original length. -/
theorem Detects.shrink (hs : Detects w L (Icc a b))
    (hw : Weight J D w) (hi : Icc a b ⊆ J) (hab : a < b)
    (ha : ∀ x ∈ J, ∀ y ∈ J, ∀ z ∈ J, L x z = L x y + L y z) :
    ∃ p q : ℝ, p < q ∧ Icc p q ⊆ Icc a b ∧ q-p = 3/4*(b-a) ∧ Detects w L (Icc p q) := by
  let u := (3*a+b)/4
  let v := (a+3*b)/4
  have hu : a < u := by dsimp [u]; linarith
  have hv : v < b := by dsimp [v]; linarith
  have hm : u < v := by dsimp [u,v]; linarith
  by_cases hl : Detects w L (Icc a v)
  · exact ⟨a,v,hu.trans hm,Icc_subset_Icc le_rfl hv.le,by dsimp [v]; ring,hl⟩
  by_cases hr : Detects w L (Icc u b)
  · exact ⟨u,b,hm.trans hv,Icc_subset_Icc hu.le le_rfl,by dsimp [u]; ring,hr⟩
  let k := L u v / ell w u v
  have left (x) (hx : x ∈ Icc a v) (y) (hy : y ∈ Icc a v) (hxy : x < y) :
      L x y = k * ell w x y := by
    have hh := (Icc_subset_Icc (le_refl a) hv.le).trans hi
    refine hw.zero_test (hh hx) (hh hy) hxy ?_
    exact Classical.byContradiction fun ne => hl ⟨x,hx,y,hy,hxy,u,⟨hu.le,hm.le⟩,v,
      right_mem_Icc.mpr (hu.trans hm).le,hm,ne⟩
  have right (x) (hx : x ∈ Icc u b) (y) (hy : y ∈ Icc u b) (hxy : x < y) :
      L x y = k * ell w x y := by
    have hh := (Icc_subset_Icc hu.le (le_refl b)).trans hi
    refine hw.zero_test (hh hx) (hh hy) hxy ?_
    exact Classical.byContradiction fun ne => hr ⟨x,hx,y,hy,hxy,u,left_mem_Icc.mpr (hm.trans hv).le,
      v,⟨hm.le,hv.le⟩,hm,ne⟩
  have eq (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) (hxy : x < y) :
      L x y / ell w x y = k := by
    apply (div_eq_iff (hw.positive (hi hx) (hi hy) hxy).ne').mpr
    by_cases h₁ : y ≤ v
    · exact left x ⟨hx.1,hxy.le.trans h₁⟩ y ⟨hy.1,h₁⟩ hxy
    by_cases h₂ : u ≤ x
    · exact right x ⟨h₂,hx.2⟩ y ⟨h₂.trans hxy.le,hy.2⟩ hxy
    have hx' := lt_of_not_ge h₂
    have hy' := hm.trans (lt_of_not_ge h₁)
    have hu' := hi (show u ∈ Icc a b from ⟨hu.le,(hm.trans hv).le⟩)
    rw [ha x (hi hx) u hu' y (hi hy),
      left x ⟨hx.1,(hx'.trans hm).le⟩ u ⟨hu.le,hm.le⟩ hx',
      right u (left_mem_Icc.mpr (hm.trans hv).le) y ⟨hy'.le,hy.2⟩ hy',← mul_add]
    unfold ell
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hw.continuous.mono (hw.interval.uIcc_subset (hi hx) hu')).intervalIntegrable
      (hw.continuous.mono (hw.interval.uIcc_subset hu' (hi hy))).intervalIntegrable]
  obtain ⟨x,hx,y,hy,hxy,z,hz,t,ht,hzt,hne⟩ := hs
  exact (hne (sub_eq_zero.mpr ((eq x hx y hy hxy).trans (eq z hz t ht hzt).symm))).elim

/-- Arbitrary localization.
Iterate shrinking until the desired length is reached. -/
theorem Detects.localize (hs : Detects w L (Icc a b))
    (hw : Weight J D w) (hi : Icc a b ⊆ J) (hab : a < b)
    (ha : ∀ x ∈ J, ∀ y ∈ J, ∀ z ∈ J, L x z = L x y + L y z) (hε : 0 < ε) :
    ∃ p q : ℝ, p < q ∧ Icc p q ⊆ Icc a b ∧ q-p < ε ∧ Detects w L (Icc p q) := by
  have h (n : ℕ) : ∃ p q : ℝ, p < q ∧ Icc p q ⊆ Icc a b ∧
      q-p = (3/4)^n*(b-a) ∧ Detects w L (Icc p q) := by
    induction n with
    | zero => exact ⟨a,b,hab,Subset.rfl,by simp,hs⟩
    | succ n ih =>
      obtain ⟨p,q,hpq,hsub,he,hp⟩ := ih
      obtain ⟨u,v,hu,hv,he',huv⟩ := hp.shrink hw (hsub.trans hi) hpq ha
      exact ⟨u,v,hu,hv.trans hsub,by rw [he',he,pow_succ',mul_assoc],huv⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3:ℝ)/4 < 1)).mul_const (b-a)
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hε).exists
  obtain ⟨p,q,hpq,hsub,he,hp⟩ := h n
  exact ⟨p,q,hpq,hsub,he.trans_lt hn,hp⟩

end Flows.Anosov.Scales
