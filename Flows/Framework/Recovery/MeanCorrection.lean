module

public import Flows.Framework.Recovery.MeanContraction

/-! # Weighted decay of successive corrections -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}

/-- Difference with a common weight.
Bound the square of the difference by twice the sum of squares. -/
theorem WeightedHeight.difference (hf : WeightedHeight f a d K)
    (hg : WeightedHeight g a d K) (hm : Measurable (fun s => f s - g s)) :
    WeightedHeight (fun s => f s - g s) a d (2*K) := by
  have hw : Measurable (fun s : ℝ => Real.exp (a*|s+d|)) := by fun_prop
  refine HeightBound.majorize (hw.mul hm) ((hf.2.1.add hg.2.1).const_mul 2) ?_
    (mul_nonneg (by norm_num) hf.1) ?_
  · intro s
    simp only [Pi.add_apply,mul_sub]
    nlinarith [sq_nonneg (Real.exp (a*|s+d|)*f s + Real.exp (a*|s+d|)*g s)]
  · simp only [Pi.add_apply,integral_const_mul]
    rw [integral_add hf.2.1 hg.2.1]
    nlinarith [hf.2.2,hg.2.2]

end
end Flows.Framework

namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}

/-- Measurability after a return.
Both the symbolic shift and the height translation depend measurably
on the past. -/
theorem measurable_move (hm : Measurable (uncurry F)) :
    Measurable (uncurry (V.movePast F)) :=
  hm.comp ((measurable_tail.comp measurable_fst).prodMk
    (measurable_snd.add (V.measurable_previousTime.comp measurable_fst)))

/-- Error cancellation at consecutive returns.
Evaluate the preceding error one return earlier. Its transported
profile then coincides with the current one at every height. -/
theorem correction_bound {A : ℕ → (ℕ → ι) → ℝ → ℝ} (n : ℕ)
    (hm : ∀ j, Measurable (uncurry (A j)))
    (h₀ : ∀ x y, WeightedHeight (fun s => V.transported U n (x,y) s - A n y s)
      a (elapsed tail V.previousTime n y) K)
    (h₁ : ∀ x y, WeightedHeight (fun s => V.transported U (n+1) (x,y) s - A (n+1) y s)
      a (elapsed tail V.previousTime (n+1) y) K) (y : ℕ → ι) :
    WeightedHeight (fun s => A (n+1) y s - V.movePast (A n) y s)
      a (elapsed tail V.previousTime (n+1) y) (2*K) := by
  obtain ⟨x,_⟩ := nonempty_of_measure_ne_zero (show T.ν univ ≠ 0 by simp [T.mass])
  have h := (h₀ (T.B.inverse (y 0) x) (tail y)).translate (V.previousTime y)
  have hd : WeightedHeight (fun s => V.transported U (n+1) (x,y) s -
      V.movePast (A n) y s) a (elapsed tail V.previousTime (n+1) y) K := by
    simp only [transported_succ,backward,elapsed,movePast]
    exact h
  have he : (fun s => (V.transported U (n+1) (x,y) s - V.movePast (A n) y s) -
      (V.transported U (n+1) (x,y) s - A (n+1) y s)) =
      (fun s => A (n+1) y s - V.movePast (A n) y s) := by funext s; ring
  rw [← he]
  apply hd.difference (h₁ x y)
  rw [he]
  exact ((hm (n+1)).sub (V.measurable_move (hm n))).comp (measurable_const.prodMk measurable_id)

/-- Geometric decay of corrections.
The earlier of the two return counts controls both errors.
The weight uses the elapsed sum at the later count. -/
theorem correction_decay {γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hL : 0 ≤ L)
    (hm : Measurable (uncurry U)) (hw : ∀ x y, WeightedHeight (U (x,y)) a 0 K)
    (he : ∀ x z y, WeightedHeight (fun s => U (x,y) s - U (z,y) s) a 0 (L*dist x z ^ γ))
    (N j : ℕ) (y : ℕ → ι) :
    WeightedHeight (V.corrections (fun n => V.plaqueMean (V.transported U n)) N (j+1) y)
      a (elapsed tail V.previousTime (N+j+1) y) (2*(L*(T.lam ^ γ)^(N+j))) := by
  have h := V.transported_error ha hγ hL hm hw he
  refine V.correction_bound (A := fun n => V.plaqueMean (V.transported U n)) (N+j)
    (fun n => V.measurable_mean (V.measurable_transport hm n)) (h (N+j)) ?_ y
  intro x z
  apply HeightBound.mono (h (N+j+1) x z)
  have hs := T.distortion.factor.le
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (pow_nonneg (Real.rpow_nonneg hs γ) _) (Real.rpow_lt_one hs T.distortion.strict hγ).le) hL

end
end Flows.Framework.YoungStructure.Realization
