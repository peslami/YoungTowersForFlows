import Flows.Billiards3D.Towers.YoungTail

/-! # Lower bounds on both signed clocks after grouping -/

open Billiard3D MeasureTheory Set Real Flows.Framework
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {hT : T.FiniteHorizon} {A : Block (periodic hT)}
    [MetricSpace A.I] {γ K δ : ℝ} {k : ℕ} {ι : Type}
open Tower Filter

namespace Branches
variable [MetricSpace A.J] (P : Branches A (periodicSteps hT) ι γ k)
    {L : ℝ} (h₂ : A.Q2 δ K) (h₃ : A.Spaced k)
    (u : A.I) (v : A.J) (U : ℝ) (D : Control T)

include h₂ h₃ D

/-- Endpoint corrections to the lower flight bound. -/
theorem first_lower (i : ι) (x : A.first.support) (hx : x ∈ P.strip i) (y : A.J) :
    let B := P.data u v U
    D.δ + A.a (P.F x).val v (P.e i y) - A.a x.val v y ≤ B.timeS x ∧
    D.δ + A.b (P.e i y) u (P.F x).val - A.b y u x.val ≤ B.timeU i y := by
  let p : A.I × A.J := (x.val,y)
  let R := periodicSteps hT
  have hp : 1 ≤ A.hit R.next p := (P.positive i).trans_eq (P.hit i x hx y).symm
  have he := A.futureTime_eq R hT h₂ h₃ v p hp
  simp only [Block.stableGap,p,R,P.revisit i x hx y] at he
  have hl := (le_mul_of_one_le_left D.gap.1.le
    (show (1:ℝ) ≤ A.hit R.next p by exact_mod_cast hp)).trans
    ((A.orbitAt p).elapsed_bounds D _).1
  have ht := (P.clocks h₂ h₃ u v U i x hx y).2.2
  intro B
  dsimp only [B,data] at ht ⊢
  dsimp only [p,R] at hl
  constructor <;> linarith only [he,ht,hl]

/-- Stable times along any valid sequence of departures.
Only the initial and final stable shifts survive the summation. -/
theorem future_lower (m : ℕ) (x : A.first.support)
    (hx : ∀ j < m, P.F^[j] x ∈ ⋃ i, P.strip i) (y : A.J) :
    ∃ y' : A.J, m*D.δ + A.a (P.F^[m] x).val v y' - A.a x.val v y ≤
      elapsed P.F (P.data u v U).timeS m x := by
  induction m generalizing x y with
  | zero => exact ⟨y,by simp [elapsed]⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hx 0 (by omega))
    obtain ⟨y',he⟩ := ih (P.F x) (fun j hj => by
      rw [← Function.iterate_succ_apply]; exact hx _ (by omega)) (P.e i y)
    refine ⟨y',?_⟩
    rw [Nat.cast_succ,Function.iterate_succ_apply,elapsed]
    linarith only [he,(P.first_lower h₂ h₃ u v U D i x hi y).1]

/-- Unstable clock over a complete word.
Read the letters in order from the most recent to the earliest. -/
theorem past_lower (w : List ι) (x : A.first.support) (y : A.J) :
    let B := P.data u v U
    w.length*D.δ + A.b (B.prefix w y) u x.val - A.b y u (B.back w x).val ≤
      B.wordTime w y := by
  let B := P.data u v U
  induction w generalizing x with
  | nil => simp [BranchData.prefix,BranchData.back,BranchData.wordTime]
  | cons i w ih =>
    have he := (P.first_lower h₂ h₃ u v U D i _ (P.inside i x) (B.prefix w y)).2
    rw [P.right] at he
    dsimp only
    rw [List.length_cons,Nat.cast_succ,BranchData.wordTime]
    change (w.length+1:ℝ)*D.δ + A.b (P.e i (B.prefix w y)) u x.val -
      A.b y u (B.back w (P.inv i x)).val ≤ B.wordTime w y + B.timeU i (B.prefix w y)
    unfold B at *
    linarith only [he,ih (P.inv i x)]

/-- All sufficiently long grouped clocks exceed one.
The grouping threshold uses the flight gap and the two offset bounds. -/
theorem eventually_positive (x₀ : A.first.support)
    (ha : ∀ x y, |A.a x v y| ≤ L) (hb : ∀ y x, |A.b y u x| ≤ L) :
    let B := P.data u v U
    ∀ᶠ m : ℕ in atTop,
      (∀ x ∈ ⋃ w, blockStrip P.F P.strip m w, 1 ≤ elapsed P.F B.timeS m x) ∧
      ∀ w : Fin m → ι, ∀ y, 1 ≤ B.wordTime (List.ofFn w) y := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((1+2*L)/D.δ)
  intro B
  filter_upwards [eventually_ge_atTop N] with m hm
  have hn := ((div_lt_iff₀ D.gap.1).mp hN).trans_le
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) D.gap.1.le)
  constructor
  · intro x hx
    obtain ⟨y,hy⟩ := P.future_lower h₂ h₃ u v U D m x
      ((block_domain _ _ _ _).mp hx) v
    unfold B
    linarith only [hy,hn,(abs_le.mp (ha (P.F^[m] x).val y)).1,(abs_le.mp (ha x.val v)).2]
  intro w y
  have he := P.past_lower h₂ h₃ u v U D (List.ofFn w) x₀ y
  simp only [List.length_ofFn] at he
  unfold B
  linarith only [he,hn,(abs_le.mp (hb ((P.data u v U).prefix (List.ofFn w) y) x₀.val)).1,
    (abs_le.mp (hb y ((P.data u v U).back (List.ofFn w) x₀).val)).2]

end Branches
end Flows.Billiards3D.Section
