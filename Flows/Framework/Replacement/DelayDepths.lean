module

public import Flows.Framework.Replacement.DelayedOrigins
public import Flows.Framework.Cancellation.ShortClocks
public import Flows.Framework.Profiles.EntryPointwise

/-! # A common finite set of earlier returns -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Topology
open NaturalExtension
variable {v : X → ℝ → ℝ} {g : M → ℝ} {L : ℝ}
variable {B γ D : ℝ}

/-- Increasing heights in a window.
Start the list when the height first reaches the lower endpoint. -/
theorem delay_indices {s : ℕ → ℝ} {c : ℝ} {N : ℕ} (hc : 0 < c)
    (hs : ∀ i, s i + c ≤ s (i+1)) (hn : 2*L ≤ N*c) :
    ∃ A : Finset ℕ, A.card = N+1 ∧ ∀ i, |s i| ≤ L → i ∈ A := by
  classical
  have hb : Monotone (fun i : ℕ => s i - i*c) := by
    apply monotone_nat_of_le_succ
    intro i
    push_cast
    linarith [hs i]
  by_cases he : ∃ n, -L ≤ s n
  · let j := Nat.find he
    have hj : -L ≤ s j := Nat.find_spec he
    refine ⟨Finset.Icc j (j+N),?_,?_⟩
    · rw [Nat.card_Icc]
      omega
    intro i hi
    have hji : j ≤ i := Nat.find_min' he (abs_le.mp hi).1
    refine Finset.mem_Icc.mpr ⟨hji,?_⟩
    have hi' : (i:ℝ) ≤ j + (N:ℝ) := by
      apply le_of_mul_le_mul_right _ hc
      linarith [hb hji,(abs_le.mp hi).2]
    exact_mod_cast hi'
  exact ⟨Finset.range (N+1),Finset.card_range _,fun i hi =>
    False.elim (he ⟨i,(abs_le.mp hi).1⟩)⟩

/-- Spacing of earlier returns.
The new departure point belongs to the corresponding strip. -/
theorem preceding_spacing (n : ℕ) (p : X × (ℕ → ι)) :
    preceding (T := T) n p + T.c ≤ preceding (T := T) (n+1) p := by
  unfold preceding
  rw [elapsed_eq,elapsed_eq,Finset.sum_range_succ]
  exact add_le_add le_rfl (T.lower _ (mem_iUnion.mpr ⟨_,T.strips.inside _ _⟩))

/-- One list for all futures.
Use the clock at a fixed reference future. Enlarge the window
by the uniform clock variation and one unit of height. -/
theorem delay_depths (T : YoungStructure ψ X Y ι) (L : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (D s : ℝ) (y : ℕ → ι), ∃ A : Finset ℕ, A.card = N ∧
      ∀ (v : X → ℝ → ℝ), (∀ x t, v x t ≠ 0 → |t| ≤ L) →
      ∀ x t, |s-t| ≤ 1 → delayedSum T v D (x,y) t =
        ∑ n ∈ A, v ((backward T.B)^[n+1] (x,y)).1
          (t-D + preceding (T := T) (n+1) (x,y)) := by
  obtain ⟨z,_⟩ := nonempty_of_measure_ne_zero (show T.ν univ ≠ 0 by simp [T.mass])
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(L+1+2*T.C)/T.c)
  refine ⟨N+1,Nat.succ_pos _,fun D s y => ?_⟩
  obtain ⟨A,hA,ha⟩ := delay_indices
    (s := fun n => s-D + preceding (T := T) (n+1) (z,y)) T.positive
    (fun n => by rw [add_assoc]; exact add_le_add le_rfl (preceding_spacing _ _))
    ((div_lt_iff₀ T.positive).mp hN).le
  refine ⟨A,hA,fun v hv x t ht => tsum_eq_sum fun n hn => ?_⟩
  by_contra h
  apply hn
  apply ha
  have h₁ := hv _ _ h
  have h₂ := preceding_holder T.distortion.exponent le_rfl (n+1) z x y
  have h₃ := Real.rpow_le_one dist_nonneg (T.distortion.diameter z x) T.distortion.exponent.le
  have h₄ := h₂.trans (mul_le_of_le_one_right
    (by linarith [T.constant] : 0 ≤ 2*T.C) h₃)
  rw [abs_le] at h₁ ht h₄ ⊢
  constructor <;> linarith

end
end Flows.Framework.YoungStructure.Realization
