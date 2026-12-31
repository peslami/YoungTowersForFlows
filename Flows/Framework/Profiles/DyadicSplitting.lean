module

public import Flows.Framework.Profiles.TentConvolution

/-! # The finite dyadic decomposition of a height function -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {r Q : ℝ} {f : ℝ → ℝ}

/-- Input operator. The zeroth index
retains the function. Later indices take a quarter difference. -/
def heightInput (Q : ℝ) (i : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  if i = 0 then f else fun s => (1/4)*(f s - f (s+dyadicWidth Q i))

/-- Output operator.
At positive indices subtract the translate by the positive width. -/
def heightOutput (Q : ℝ) (i : ℕ) (f : ℝ → ℝ) (s : ℝ) :=
  let r := dyadicWidth Q i
  if i = 0 then tentAverage r f s else tentAverage r f s - tentAverage r f (s-r)

/-- Agreement on profiles. Apply the scalar input
operator at each fixed future. -/
theorem Profile.input_eq {X Y : Type*} [MeasurableSpace X] (u : Profile X Y)
    (Q : ℝ) (i : ℕ) (x : X) :
    (u.scaleInput Q i).value x = heightInput Q i (u.value x) := by
  by_cases h : i = 0 <;> simp [scaleInput,heightInput,h,quarter]

/-- Adjacent widths. Each step halves the width. -/
theorem dyadic_double (Q : ℝ) (i : ℕ) : 2*dyadicWidth Q (i+1) = dyadicWidth Q i := by
  unfold dyadicWidth
  rw [pow_succ]
  ring

/-- One scale. Refinement turns each positive
index into the difference of successive averages. -/
theorem split_step (hf : LocallyIntegrable f volume) (Q : ℝ) (i : ℕ) (s : ℝ) :
    heightOutput Q (i+1) (heightInput Q (i+1) f) s =
      tentAverage (dyadicWidth Q (i+1)) f s - tentAverage (dyadicWidth Q i) f s := by
  have hr : 0 < dyadicWidth Q (i+1) := by unfold dyadicWidth; positivity
  have he := average_refinement hf hr s
  rw [dyadic_double] at he
  simp only [heightInput,heightOutput,Nat.succ_ne_zero,ite_false,
    average_quarter hf,sub_add_cancel]
  linarith

/-- Finite splitting.
The identity holds pointwise for every locally integrable function. -/
theorem split_finite (hf : LocallyIntegrable f volume) (Q : ℝ) (n : ℕ) (s : ℝ) :
    (∑ i ∈ Finset.range (n+1), heightOutput Q i (heightInput Q i f) s) =
      tentAverage (dyadicWidth Q n) f s := by
  induction n with
  | zero => simp [heightInput,heightOutput]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,split_step hf]
    ring

/-- Square integrable inputs.
The finite identity applies to every representative in L². -/
theorem split_L2 (hf : MemLp f 2 volume) (Q : ℝ) (n : ℕ) (s : ℝ) :
    (∑ i ∈ Finset.range (n+1), heightOutput Q i (heightInput Q i f) s) =
      tentAverage (dyadicWidth Q n) f s :=
  split_finite (hf.locallyIntegrable (by norm_num)) Q n s

end
end Flows.Framework
