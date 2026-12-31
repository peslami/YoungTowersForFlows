module

public import Flows.Framework.Cancellation.ShortTransfer

/-! # Variation of preceding times at a common symbolic past -/

@[expose] public section
open Function
namespace Flows.Framework.YoungStructure.Realization
open Past Tower
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι} {γ : ℝ}

/-- Finite clock identity.
Start at any geometric past `p` at the earliest return. Following
the finite word cancels all intermediate shifts, with no restriction
on the symbolic past `y`. -/
theorem preceding_word (n : ℕ) (x : X) (y : ℕ → ι) (p : Y) :
    preceding (T := T) n (x,y) =
      T.B.wordTime (pastWord y n) p + T.B.shift x (T.B.prefix (pastWord y n) p) -
      T.B.shift ((backward T.B)^[n] (x,y)).1 p := by
  induction n generalizing x y with
  | zero => simp [preceding,elapsed,pastWord,BranchData.wordTime,BranchData.prefix]
  | succ n ih =>
    have hw : pastWord y (n+1) = y 0 :: pastWord (tail y) n := by
      unfold pastWord
      rw [List.ofFn_succ]
      rfl
    have h := T.clock (y 0) _ (T.strips.inside _ x) (T.B.prefix (pastWord (tail y) n) p)
    rw [T.strips.right] at h
    have he := ih (T.B.inverse (y 0) x) (tail y)
    unfold preceding at he ⊢
    rw [elapsed,iterate_succ_apply,hw,BranchData.wordTime]
    simp only [backward,BranchData.prefix,List.foldr_cons] at h he ⊢
    linarith

/-- Origin shift at the input exponent.
At fixed past `p` the future diameter bound permits any positive
exponent `γ` up to the geometric exponent. -/
theorem shift_holder (hg : 0 < γ) (hz : γ ≤ T.ζ) (x z : X) (p : Y) :
    |T.B.shift x p - T.B.shift z p| ≤ T.C * dist x z ^ γ :=
  (T.regular x z p).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge_of_imp dist_nonneg (T.distortion.diameter x z)
      hz (fun _ h => by linarith)) (zero_le_one.trans T.constant))

/-- Future separation after inverse returns.
Following the same word does not increase the distance raised to
the positive exponent `γ`. -/
theorem backward_holder (hg : 0 < γ) (n : ℕ) (x z : X) (y : ℕ → ι) :
    dist ((backward T.B)^[n] (x,y)).1 ((backward T.B)^[n] (z,y)).1 ^ γ ≤ dist x z ^ γ :=
  Real.rpow_le_rpow dist_nonneg ((backward_pair (T := T) n x z y).2.trans
    (mul_le_of_le_one_left dist_nonneg
      (pow_le_one₀ T.distortion.factor.le T.distortion.strict.le))) hg.le

/-- Variation of the preceding time.
Use the same geometric past at the earliest return for both futures.
The unstable word time cancels, leaving only the two endpoint shifts. -/
theorem preceding_holder (hg : 0 < γ) (hz : γ ≤ T.ζ)
    (n : ℕ) (x z : X) (y : ℕ → ι) :
    |preceding (T := T) n (x,y) - preceding (T := T) n (z,y)| ≤
      2*T.C * dist x z ^ γ := by
  rw [preceding_word n x y T.start,preceding_word n z y T.start,
    sub_sub_sub_comm,add_sub_add_left_eq_sub,two_mul,add_mul]
  refine (abs_sub _ _).trans (add_le_add (shift_holder hg hz _ _ _)
    ((shift_holder hg hz _ _ _).trans ?_))
  exact mul_le_mul_of_nonneg_left (backward_holder hg n x z y) (zero_le_one.trans T.constant)

/-- Uniform estimates for the two clocks.
One constant `L` controls the elapsed time and the change of origin
at every return depth and every common past. -/
theorem short_clocks (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ n : ℕ, ∀ x z : X, ∀ y : ℕ → ι,
        |preceding (T := T) n (x,y) - preceding (T := T) n (z,y)| ≤ L * dist x z ^ γ) ∧
      (∀ x z : X, ∀ p : Y, |T.B.shift x p - T.B.shift z p| ≤ L * dist x z ^ γ) ∧
      ∀ n : ℕ, ∀ x z : X, ∀ y : ℕ → ι,
        dist ((backward T.B)^[n] (x,y)).1 ((backward T.B)^[n] (z,y)).1 ^ γ ≤ dist x z ^ γ := by
  have hc := zero_le_one.trans T.constant
  refine ⟨2*T.C,by positivity,preceding_holder hg hz,?_,backward_holder hg⟩
  intro x z p
  exact (shift_holder hg hz x z p).trans (mul_le_mul_of_nonneg_right
    (by linarith) (by positivity))

end
end Flows.Framework.YoungStructure.Realization
