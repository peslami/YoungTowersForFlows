module

public import Flows.Framework.Profiles.PartitionOutput

/-! # Centering one translated piece -/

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
variable [MetricSpace X] {w : Profile X Y}

/-- Uniform mass bound. The constant test on a
unit amplitude gives a bound below two, independent of its past. -/
theorem Amplitude.mass_le_two (h : u.Amplitude γ 1)
    (ψ : BorelFlow M) (ho : Measurable o) (hn : ν univ = 1) : |u.mass ν| ≤ 2 := by
  have ht := h.observe one_pos ψ ho hn 0 (g := fun _ => 1)
    measurable_const one_pos.le (fun _ => by simp)
  have e : u.observe ψ o ν 0 (fun _ => 1) = u.mass ν := by simp [Profile.observe,mass]
  rw [e] at ht
  exact ht.trans (by simp)

/-- Centering after moving one piece.
Use the translated piece once and correct the reference at index zero.
The coefficient bound is uniform in the window and translation. -/
theorem Reference.piece (hw : w.Reference) (ψ : BorelFlow M) (ho : Measurable o)
    (hn : ν univ = 1) (γ : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℝ, 1 ≤ R → ∀ (p : Profile X Y) (b : ℝ), |b| ≤ R →
      (p.shift (-b)).Amplitude γ 1 → ∀ i : ℕ,
      ∃ (m : ℕ) (a : ℕ → Profile X Y) (c v : ℕ → ℝ),
        (∀ j < m, ((a j).past = p.past ∨ (a j).past = w.past) ∧
          (a j).Amplitude γ 1 ∧ |v j| ≤ R) ∧
        (∑ j ∈ Finset.range m, |c j|) ≤ D*R ∧
        ∀ (Q t : ℝ) (g : M → ℝ), p.centered w ψ o ν Q i t g =
          ∑ j ∈ Finset.range m, c j * (a j).centered w ψ o ν Q i (t+v j) g := by
  obtain ⟨K,hk,hs⟩ := hw.steps (M := M) hn γ
  refine ⟨8*K+1,by positivity,fun R hr p b hb hu i => ?_⟩
  obtain ⟨n,d,z,hn',hz,ha,ht,he⟩ := hs b
  let C := if i = 0 then p.mass ν * K else 0
  refine ⟨n+1,fun j => if j = 0 then p.shift (-b) else z,
    fun j => if j = 0 then 1 else C,fun j => if j = 0 then b else (j-1 : ℕ)*d,?_,?_,?_⟩
  · rintro (_|j) hj
    · exact ⟨Or.inl rfl,hu,hb⟩
    have h := ht j (Nat.lt_of_succ_lt_succ hj) 0
    simp only [zero_add,mem_uIcc] at h
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    refine ⟨Or.inr hz,ha,abs_le.mpr ?_⟩
    obtain ⟨hl,hh⟩ := abs_le.mp hb
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> constructor <;> linarith
  · have hm := hu.mass_le_two ψ ho hn
    rw [mass_shift] at hm
    have hc : |C| ≤ 2*K := by
      unfold C
      split
      · rw [abs_mul,abs_of_pos hk]
        exact mul_le_mul_of_nonneg_right hm hk.le
      simp [hk.le]
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero,ite_false,ite_true,abs_one,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
    have hl := mul_le_mul (show (n : ℝ) ≤ 4*R by linarith) hc (abs_nonneg _) (by linarith)
    linarith
  · intro Q t g
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero,ite_false,ite_true,Nat.add_sub_cancel,one_mul]
    by_cases hi : i = 0
    · subst i
      have e := congrArg (fun r => p.mass ν * r) (he ψ o Q t g)
      rw [Finset.mul_sum] at e
      simp only [← mul_assoc] at e
      simp only [C,ite_true,← e]
      simp only [centered,observe_output_shift,add_neg_cancel_right,mass_shift,ite_true]
      ring
    simp [C,hi,centered,observe_output_shift]

end Profile
end
end Flows.Framework
