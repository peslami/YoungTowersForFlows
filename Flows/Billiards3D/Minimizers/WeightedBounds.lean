import Flows.Billiards3D.Exchange.Follow

/-! # Weighted estimates before testing the physical flights -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {x : Positions} {l r i : ℤ} {n : ℕ}

variable (d : Control T)

/-- Exponential scale for velocity and transverse displacement. -/
def speedRate := rate d / 2

theorem speedRate_pos : 0 < speedRate d := half_pos (rate_pos d)

/-- Bounds on one supplying half. The initial position is fixed or lies at the join. -/
structure Weighted (w : Orbit T) (x : Positions) (l r : ℤ) (s t : ℝ) : Prop where
  near : ∀ j ∈ Icc l r, x j ∈ zone T (w.ball j)
  first : ‖a w x l‖ ≤ t * scale s l
  vel : ∀ j ∈ Ico l r, ‖b w x j‖ ≤ t * scale s j
  pos : ∀ j ∈ Icc l r, w.cosine j * ‖a w x j‖^2 ≤ (t * scale s j)^2

theorem half_estimates :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (w : Orbit T) (x : Positions) (l r : ℤ) (t : ℝ),
      0 ≤ t → Close w x t → Part w x l r →
      ‖a w x l‖ ≤ t * scale (speedRate d) l →
      (∀ i ∈ Ico l r, (0 ≤ i ∧ Part w x 0 (i+1) ∧ 0 ≤ scalar w x (i+1)) ∨
        (i < 0 ∧ Part w x i 0 ∧ scalar w x i ≤ 0)) →
      Weighted w x l r (speedRate d) (B*t) := by
  let s := speedRate d
  have hs : 0 < s := speedRate_pos d
  have hr : 2*s ≤ rate d := by unfold s speedRate; linarith
  let A := √(prefactor d / (d.δ/2))
  let G := √(d.R * prefactor d)
  let B := max 1 (max A (G * exp s))
  have hb : 1 ≤ B := le_max_left _ _
  have hb' : A ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hg : G * exp s ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one hb
  refine ⟨B,hb,fun w x l r t ht hc hp hf h => ?_⟩
  have hstart := hf.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left ht hb) (scale_pos s l).le)
  refine ⟨hp.near,hstart,?_,?_⟩
  · intro j hj
    obtain ⟨_,he⟩ := exp_drop d hc (h j hj)
    have hv := (step d hp hj).1.trans he
    exact (velocity_estimate d ht (norm_nonneg _) hr hv).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb' ht) (scale_pos s j).le)
  intro j hj
  rcases hj.1.eq_or_lt with hlj|hlj
  · subst j
    exact (mul_le_of_le_one_left (sq_nonneg _) (w.cosine_le_one l)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hstart 2)
  obtain ⟨k,rfl⟩ : ∃ k : ℤ, j = k+1 := ⟨j-1,by omega⟩
  have hk : k ∈ Ico l r := ⟨by omega,by have := hj.2; omega⟩
  obtain ⟨_,he⟩ := exp_drop d hc (h k hk)
  have hR := d.radius_pos
  have hP := prefactor_pos d
  have he' := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (scale_square hr k) hP.le) (sq_nonneg t))
  have hG : G^2 = d.R * prefactor d := sq_sqrt (by positivity)
  have ht' : G * t * scale s k ≤ B * t * scale s (k+1) := by
    have hgn : 0 ≤ G := Real.sqrt_nonneg _
    calc
      _ ≤ G * t * (exp s * scale s (k+1)) :=
        mul_le_mul_of_nonneg_left (scale_step hs.le k) (mul_nonneg hgn ht)
      _ = G * exp s * t * scale s (k+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg ht)
        (scale_pos s _).le
  refine ((step d hp hk).2.trans (mul_le_mul_of_nonneg_left he' hR.le)).trans ?_
  have hgn : 0 ≤ G := Real.sqrt_nonneg _
  have hsk := scale_pos s k
  calc
    _ = (G * t * scale s k)^2 := by rw [mul_pow,mul_pow,hG]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ht' 2

theorem joined_estimates {e : ℝ} (he : 0 < e) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (n : ℕ) (w u : Orbit T) (x : Positions) (t : ℝ),
      Joined (some n) w u x → e ≤ w.cosine 0 →
      ‖w.q 0 - u.q 0‖ ≤ t → ‖w.v 0 - u.v 0‖ ≤ t →
      Close w x (B*t) ∧ Weighted w x (-n) 0 (speedRate d) (B*t) ∧
      Weighted u x 0 n (speedRate d) (B*t) := by
  obtain ⟨J,hJ,hjoin⟩ := join_bound d he
  obtain ⟨B,hB,hhalf⟩ := half_estimates d
  refine ⟨B*J,one_le_mul_of_one_le_of_one_le hB hJ,fun n w u x t h hc hq hv => ?_⟩
  have hl : Inside (some n) (-1) := by simpa using h.middle.left.1
  have hr : Inside (some n) 1 := by simpa using h.middle.right.2
  obtain ⟨hw,hu⟩ := hjoin w u x t hc hq hv (h.past hl) (h.left d hl (by decide))
    (h.future hr) (h.right d hr (by decide))
  have ht := (norm_nonneg _).trans hw.1
  rw [mul_assoc]
  refine ⟨hw.mono (le_mul_of_one_le_left ht hB),?_,?_⟩
  · have ha : Inside (some n) (-(n:ℤ)) := by intro m hm; cases hm; omega
    apply hhalf w x _ _ _ ht hw (h.past ha)
    · rw [a,(h.ends n rfl).1,sub_self,norm_zero]
      exact mul_nonneg ht (scale_pos _ _).le
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := hi
    have hf : Inside (some n) i := by intro m hm; cases hm; omega
    exact .inr ⟨hi₂,h.past hf,h.left d hf hi₂.le⟩
  · have ha : Inside (some n) n := by intro m hm; cases hm; omega
    apply hhalf u x _ _ _ ht hu (h.future ha)
    · simpa only [scale_zero,mul_one] using hu.1
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := hi
    have hf : Inside (some n) (i+1) := by intro m hm; cases hm; omega
    exact .inl ⟨hi₁,h.future hf,h.right d hf (by omega)⟩

end Flows.Billiards3D.Section.Polygon
