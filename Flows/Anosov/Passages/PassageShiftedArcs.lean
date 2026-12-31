module

public import Flows.Anosov.Passages.PassageSimultaneous

/-! # Contraction at shifted times -/

@[expose] public section
open Set Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]

/-- Bounded correction to a contracting time.
Extend by two time units in the contracting direction and control the bounded remainder. -/
theorem shifted_arcs (A : Flow M) :
    ∃ C ν : ℝ, 0 < C ∧ 0 < ν ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 ≤ u →
      ∀ r : ℝ, 0 ≤ r → ∀ γ : ℝ → M, length A γ ≤ ENNReal.ofReal r →
      (Tangent A.stable γ →
        dist (A.act (u+t) (γ 0)) (A.act (u+t) (γ 1)) ≤ C * exp (-ν*u) * r) ∧
      (Tangent A.unstable γ →
        dist (A.act (-u+t) (γ 0)) (A.act (-u+t) (γ 1)) ≤ C * exp (-ν*u) * r) := by
  obtain ⟨K,ν,hK,hν,h⟩ := Plante.rates A
  obtain ⟨L,hL,hl⟩ := Heights.fixed_time A (-2)
  obtain ⟨D,hD,hd⟩ := Heights.fixed_time A 2
  have hl' := zero_lt_one.trans_le hL
  have hd' := zero_lt_one.trans_le hD
  refine ⟨max L D*K,ν,by positivity,hν,?_⟩
  intro t ht u hu r hr γ hg
  have h₀ (v : ℝ) (hv : u ≤ v) : K * exp (-ν*v) * r ≤ K * exp (-ν*u) * r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hv (neg_nonpos.mpr hν.le))) hK.le) hr
  obtain ⟨ha,hb⟩ := abs_le.mp ht
  constructor
  · intro hs
    have he := hs.distance (h (u+t+2) (by linarith)).1 hr hg
    have hh := (hl (A.act (u+t+2) (γ 0)) (A.act (u+t+2) (γ 1))).trans
      (mul_le_mul_of_nonneg_left (he.trans (h₀ _ (by linarith))) hl'.le)
    rw [A.add,A.add,show -2+(u+t+2) = u+t by ring] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_right (le_max_left L D)
      (show 0 ≤ K * exp (-ν*u) * r by positivity)).trans_eq (by ring))
  intro hs
  have he := hs.distance (h (u-t+2) (by linarith)).2 hr hg
  have hh := (hd (A.act (-(u-t+2)) (γ 0)) (A.act (-(u-t+2)) (γ 1))).trans
    (mul_le_mul_of_nonneg_left (he.trans (h₀ _ (by linarith))) hd'.le)
  rw [A.add,A.add,show 2+ -(u-t+2) = -u+t by ring] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right (le_max_right L D)
    (show 0 ≤ K * exp (-ν*u) * r by positivity)).trans_eq (by ring))

end Flows.Anosov.Passage
