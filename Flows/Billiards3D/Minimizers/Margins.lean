import Flows.Billiards3D.Minimizers.Clearance
import Flows.Billiards3D.Minimizers.ReflectionErrors
import Flows.Billiards3D.Minimizers.WeightedBounds

/-! # Signed endpoint tests and third-ball separation on individual flights -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {x : Positions} {l r i : ℤ} {n : ℕ}

/-- Squared incidence and clearance on the complete closed reference leg. -/
structure Margins (w : Orbit T) (i : ℤ) (m : ℝ) : Prop where
  start : m ≤ w.radius i ^ 2 * w.cosine i ^ 2
  finish : m ≤ w.radius (i+1) ^ 2 * w.cosine (i+1) ^ 2
  third : RefClear w i m

/-- A positive flight, the two signed endpoint margins and third-ball clearance.
The outgoing and incoming signs themselves are supplied by Turns. -/
structure SafeLeg (w : Orbit T) (x : Positions) (i : ℤ) (m : ℝ) : Prop where
  pos : 0 < length x i
  start : m ≤ w.radius i ^ 2 * ⟪velocity x i,T.nrm (x i)⟫ ^ 2
  finish : m ≤ w.radius (i+1) ^ 2 * ⟪velocity x i,T.nrm (x (i+1))⟫ ^ 2
  third : PolyClear w x i m

/-- Intermediate estimates still relative to the supplying reference. -/
structure LegControl (w : Orbit T) (x : Positions) (i : ℤ) (D m : ℝ) : Prop where
  pos : 0 < length x i
  velocityBound : ‖b w x i‖ ≤ D
  projection : ∃ t : ℝ, ‖a w x i - t • w.v i‖ ≤ D
  incidence : ‖b w x i‖ ≤ w.cosine i / 4 ∧ ‖b w x i‖ ≤ w.cosine (i+1) / 4
  third : PolyClear w x i (m/2)

/-- The common size bound follows from the same squared test as the velocity
comparison. In particular it requires no uniform angle away from the join. -/
theorem control_vertex (d : Control T) {D m ε : ℝ}
    (he : 0 < ε) (hD : 0 ≤ D) (hs : D ≤ ε^2)
    (hK : 4 * d.R^2 * D ≤ m)
    (hm : m ≤ w.radius i ^ 2 * w.cosine i ^ 2)
    (hw : w.cosine i * ‖a w x i‖^2 ≤ D^2) :
    D ≤ w.cosine i / 4 ∧ ‖a w x i‖ ≤ ε := by
  have hc := w.cosine_pos i
  have hr := d.radius_pos
  have hr' : w.radius i ≤ d.R := d.radius _
  have h₁ : 4 * d.R^2 * D ≤ d.R^2 * w.cosine i :=
    (hK.trans hm).trans (mul_le_mul
      (pow_le_pow_left₀ (w.radius_pos i).le hr' 2)
      (by rw [sq]; exact mul_le_of_le_one_right hc.le (w.cosine_le_one i))
      (sq_nonneg _) (sq_nonneg _))
  have h₂ : D ≤ w.cosine i / 4 := by
    have : 4*D ≤ w.cosine i := by
      apply le_of_mul_le_mul_left _ (pow_pos hr 2)
      linarith only [h₁]
    linarith only [this]
  refine ⟨h₂,(sq_le_sq₀ (norm_nonneg _) he.le).mp ?_⟩
  apply le_of_mul_le_mul_left _ hc
  rw [sq D] at hw
  exact hw.trans (mul_le_mul (by linarith only [h₂,hc]) hs hD hc.le)

theorem safe_from_turns {α m D : ℝ} (hα : 0 ≤ α) (hm : 0 < m)
    (ht : Turns n w u x) (hi : Leg (some n) i) (z : Orbit T)
    (hc : LegControl z x i D m)
    (h₀ : m ≤ exp α * (z.radius i ^ 2 * sourceCos w u i ^ 2))
    (h₁ : m ≤ exp α * (z.radius (i+1) ^ 2 * sourceCos w u (i+1) ^ 2)) :
    SafeLeg z x i (m / (4 * exp α)) := by
  have he := Real.one_le_exp_iff.mpr hα
  have hpos : 0 < 4 * exp α := by positivity
  obtain ⟨hs,hf⟩ := ht.squared hi (z.radius i) (z.radius (i+1))
  refine ⟨hc.pos,le_trans ?_ hs,le_trans ?_ hf,?_⟩
  · rw [div_le_iff₀ hpos]
    linarith only [h₀]
  · rw [div_le_iff₀ hpos]
    linarith only [h₁]
  intro b hb hb' t h
  exact (div_le_div_of_nonneg_left hm.le (by norm_num : (0:ℝ) < 2)
    (by linarith only [he])).trans (hc.third b hb hb' t h)

end Flows.Billiards3D.Section.Polygon
end
