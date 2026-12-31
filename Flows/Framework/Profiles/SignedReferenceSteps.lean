module

public import Flows.Framework.Profiles.SmoothReference

/-! # Subdivision of signed reference shifts -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology
namespace Profile
variable [MeasurableSpace Y] [MeasurableSpace M] {ψ : BorelFlow M} {o : X × Y → M}
    {ν : Measure X} {g : M → ℝ}

omit [MeasurableSpace Y] in
/-- One step. Centering the translated reference
subtracts exactly the original observation. -/
theorem Reference.step (h : u.Reference) (hn : ν univ = 1) (hk : 0 < K)
    (ψ : BorelFlow M) (o : X × Y → M) (Q v t : ℝ) (g : M → ℝ) :
    (u.output Q 0).observe ψ o ν (t+v) g - (u.output Q 0).observe ψ o ν t g =
      K * ((u.shift v).scale K⁻¹).centered u ψ o ν Q 0 t g := by
  rw [centered_scale,← mul_assoc,mul_inv_cancel₀ hk.ne',one_mul]
  simp [centered,mass_shift,h.mass hn,observe_output_shift]

omit [MeasurableSpace Y] in
/-- For the second assertion of Lemma 5.3. Signed reference shifts.
The number of steps grows at most linearly. Their common amplitude
and the time offsets are independent of the test and starting time. -/
theorem Reference.steps [MetricSpace X] (h : u.Reference) (hn : ν univ = 1) (γ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : ℝ, ∃ (n : ℕ) (v : ℝ) (w : Profile X Y),
      (n : ℝ) ≤ 2*(1+|b|) ∧ w.past = u.past ∧ w.Amplitude γ 1 ∧
      (∀ k : ℕ, k < n → ∀ t : ℝ, t + k*v ∈ uIcc t (t+b)) ∧
      ∀ (ψ : BorelFlow M) (o : X × Y → M) (Q t : ℝ) (g : M → ℝ),
        (u.output Q 0).observe ψ o ν (t+b) g - (u.output Q 0).observe ψ o ν t g =
          ∑ k ∈ Finset.range n, K * w.centered u ψ o ν Q 0 (t + k*v) g := by
  obtain ⟨K,hk,hu⟩ := h.units
  refine ⟨K,hk,fun b => ?_⟩
  let n := ⌈2*|b|⌉₊ + 1
  have hp : 0 < (n : ℝ) := by unfold n; positivity
  let v := b / n
  have he : n*v = b := mul_div_cancel₀ _ hp.ne'
  have hv : |v| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    unfold n
    push_cast
    linarith [Nat.le_ceil (2*|b|)]
  refine ⟨n,v,(u.shift v).scale K⁻¹,?_,rfl,hu v hv γ,?_,?_⟩
  · unfold n
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*|b| by positivity)]
  · intro k hkn t
    have ha : (k : ℝ) ≤ n := by exact_mod_cast hkn.le
    rw [mem_uIcc]
    rcases le_total 0 v with hv'|hv'
    · exact Or.inl ⟨le_add_of_nonneg_right (by positivity),
        add_le_add_right ((mul_le_mul_of_nonneg_right ha hv').trans_eq he) _⟩
    · exact Or.inr ⟨add_le_add_right (he.symm.trans_le (mul_le_mul_of_nonpos_right ha hv')) _,
        add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) hv')⟩
  · intro ψ o Q t g
    let F (k : ℕ) := (u.output Q 0).observe ψ o ν (t+k*v) g
    have ht := Finset.sum_range_sub F n
    rw [← show F n = (u.output Q 0).observe ψ o ν (t+b) g by simp [F,he],
        ← show F 0 = (u.output Q 0).observe ψ o ν t g by simp [F],← ht]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [F,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
    exact h.step hn hk ψ o Q v _ g

end Profile
end
end Flows.Framework
