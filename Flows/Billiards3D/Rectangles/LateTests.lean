import Flows.Billiards3D.Flow.BorelAction
import Flows.Billiards3D.Rectangles.Clauses
import Flows.Framework.Plaques.HolderEnvelope

/-! # Late observations on a stable plaque -/

open Billiard3D Real Set
noncomputable section
namespace Flows.Billiards3D.Section.Block
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} (A : Block S) {C B c : ℝ}

/-- Q8. Compare late observations for two
section states with the same future. -/
def Q8 (ψ : Framework.BorelFlow M) (c C : ℝ) : Prop :=
  ∀ x y v, |A.a x y v| ≤ C ∧ ∀ g : M → ℝ, Framework.HolderControl g 1 1 →
    ∀ l t : ℝ, 1 ≤ l → C*l ≤ t →
      (∫ s in -l..l, |g (ψ.act (t+s) (A.point (x,v))) -
        g (ψ.act (t+s-A.a x y v) (A.point (x,y)))|^2) ≤ C * exp (-c*(t-C*l))

variable {A} {ψ : Framework.BorelFlow M}

/-- The larger constant delays the lower time cutoff
and increases the permitted upper bound at every remaining time. -/
theorem Q8.enlarge (h : A.Q8 ψ c C) (hc : 1 ≤ C) (hp : 0 < c) (hb : C ≤ B) :
    A.Q8 ψ c B := by
  intro x y v
  refine ⟨(h x y v).1.trans hb,?_⟩
  intro g hg l t hl ht
  have hx := mul_le_mul_of_nonneg_right hb (zero_le_one.trans hl)
  refine ((h x y v).2 g hg l t hl (hx.trans ht)).trans ?_
  exact mul_le_mul hb (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sub_le_sub_left hx _)
    (neg_nonpos.mpr hp.le))) (exp_pos _).le (zero_le_one.trans (hc.trans hb))

end Flows.Billiards3D.Section.Block
