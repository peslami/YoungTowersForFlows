module

public import Flows.Framework.Replacement.TowerInput

/-! # A uniform bound on the number of contributing origins -/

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

/-- Separated heights.
Locate the last height above the lower endpoint of the window.
A fixed number of preceding indices then covers the whole window. -/
theorem window_indices {s : ℤ → ℝ} {c : ℝ} {N : ℕ} (hc : 0 < c)
    (hs : ∀ i, s (i+1) + c ≤ s i) (hn : 2*L ≤ N*c) :
    ∃ A : Finset ℤ, A.card = N+1 ∧ ∀ i, |s i| ≤ L → i ∈ A := by
  obtain ⟨j,⟨hj,hj'⟩,_⟩ := Suspension.crossing (f := fun i => s i + L) hc
    (fun i => by linarith [hs i])
  have ha : StrictAnti s := strictAnti_int_of_succ_lt fun i => by linarith [hs i]
  have hb : Antitone (fun i : ℤ => s i + i*c) := by
    apply antitone_int_of_succ_le
    intro i
    push_cast
    linarith [hs i]
  refine ⟨Finset.Icc (j-N) j,?_,?_⟩
  · rw [Int.card_Icc]
    omega
  intro i hi
  have hij : i ≤ j := by
    by_contra! h
    linarith [(abs_le.mp hi).1,ha.antitone (show j+1 ≤ i by omega)]
  refine Finset.mem_Icc.mpr ⟨?_,hij⟩
  have hi' : (j:ℝ) - N ≤ i := by
    apply le_of_mul_le_mul_right _ hc
    linarith [(abs_le.mp hi).2,hb hij]
  exact_mod_cast hi'

/-- Finite set of origins.
The set depends on the tower point and the height bound alone. -/
theorem finite_origins (L : ℝ) : ∃ N : ℕ, 0 < N ∧
    ∀ z, ∃ A : Finset ℤ, A.card = N ∧ ∀ i, |(V.D.atOrigin i z).2| ≤ L → i ∈ A := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*L/V.D.c)
  refine ⟨N+1,Nat.succ_pos _,fun z => window_indices V.D.positive ?_
    ((div_lt_iff₀ V.D.positive).mp hN).le⟩
  intro i
  rw [V.D.origin_next]
  change (V.D.atOrigin i z).2 - V.D.r (V.D.atOrigin i z).1 + V.D.c ≤ _
  linarith [V.D.lower (V.D.atOrigin i z).1]

/-- Uniform tower bound.
The constant is independent of the profile and its size. -/
theorem towerInput_bound (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : X → ℝ → ℝ) (B : ℝ),
      (∀ x s, v x s ≠ 0 → |s| ≤ L) → (∀ x s, |v x s| ≤ B) →
      ∀ z, |V.towerInput v z| ≤ C * B := by
  obtain ⟨N,hN,hn⟩ := V.finite_origins L
  have ht := V.input_mean_pos
  refine ⟨(∫ x, T.B.timeS x ∂T.ν) * N,by positivity,?_⟩
  intro v B hs hb z
  obtain ⟨A,hA,ha⟩ := hn z
  rw [towerInput,abs_mul,abs_of_pos ht,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ht.le
  unfold periodize
  rw [tsum_eq_sum (s := A) (fun i hi => by
    by_contra hn
    exact hi (ha i (hs _ _ hn))),← Real.norm_eq_abs]
  refine (norm_sum_le_of_le A (n := fun _ => B) (fun i _ =>
    (Real.norm_eq_abs _).le.trans (hb _ _))).trans ?_
  rw [Finset.sum_const,hA,nsmul_eq_mul]

end
end Flows.Framework.YoungStructure.Realization
