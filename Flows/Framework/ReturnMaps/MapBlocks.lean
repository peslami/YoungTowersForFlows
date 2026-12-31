module

public import Flows.Framework.ReturnMaps.FutureMeasure
public import Flows.Framework.Towers.BlockReturns

/-! # Positive times for all sufficiently long words -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
open Tower Past
variable {S X ι M : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S}
namespace MapSection
variable {D : MapSection P X ι} {C α : ℝ}
open scoped ENNReal
variable [Countable ι] [MeasurableSingletonClass ι]
variable (H : Alignment D.rectangle) {c : ℝ}

/-- Unstable time along a word. Fix the arrival
future and the departure past. The interior displacements cancel
when the last return is added to the preceding returns. -/
theorem word_lower (hc : 0 < c) (ht : ∀ p, c ≤ P.τ p)
    (w : List ι) (x : X) (y : ℕ → ι) :
    w.length*c + H.U (x,(branches H).prefix w y) -
      H.U ((branches H).back w x,y) ≤ (branches H).wordTime w y := by
  induction w generalizing x with
  | nil => simp [BranchData.prefix,BranchData.back,BranchData.wordTime]
  | cons i w ih =>
    let v := (branches H).prefix w y
    have he := (H.formulas i (D.pre i x) (D.inside i x) v).2
    rw [RectangleReturn.adjusted,D.rectangle.branch i _ (D.inside i x)] at he
    change H.timeU i v = _ + H.U (D.F (D.pre i x),prepend i v) - _ at he
    rw [D.right] at he
    rw [List.length_cons,Nat.cast_succ,BranchData.wordTime]
    change (w.length + 1 : ℝ)*c + H.U (x,prepend i v) -
      H.U ((branches H).back w (D.pre i x),y) ≤ (branches H).wordTime w y + H.timeU i v
    rw [he]
    dsimp only [v]
    linarith only [ih (D.pre i x),D.time_lower hc ht (D.pre i x,(branches H).prefix w y)]

/-- A common grouping length. Given a target
time, every sufficiently long word exceeds it in both clocks.
The bound holds for all pasts and all futures. -/
theorem positive_blocks (hc : 0 < c) (ht : ∀ p, c ≤ P.τ p) (T : ℝ) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ (∀ x, T ≤ elapsed D.F H.timeS k x) ∧
      ∀ w : Fin k → ι, ∀ y, T ≤ (branches H).wordTime (List.ofFn w) y := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((T + 2*(H.K + |H.offset|))/c)
  filter_upwards [eventually_ge_atTop n,eventually_gt_atTop 0] with k hk hk'
  have h := (div_lt_iff₀ hc).mp (hn.trans_le (Nat.cast_le.mpr hk))
  refine ⟨hk',fun x => ?_,fun w y => ?_⟩
  · have hs : k*c - 2*H.K ≤ elapsed D.F H.timeS k x :=
      (clock_lower H hc ht (x,H.y₀) k).1
    linarith only [h,hs,abs_nonneg H.offset]
  · have hu := word_lower H hc ht (List.ofFn w) H.x₀ y
    rw [List.length_ofFn] at hu
    linarith only [h,hu,
      (abs_le.mp (H.bounds (H.x₀,(branches H).prefix (List.ofFn w) y)).2.1).1,
      (abs_le.mp (H.bounds ((branches H).back (List.ofFn w) H.x₀,y)).2.1).2]

end MapSection
end Flows.Framework
