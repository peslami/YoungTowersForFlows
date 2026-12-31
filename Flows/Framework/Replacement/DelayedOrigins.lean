module

public import Flows.Framework.Replacement.InputCount
public import Flows.Framework.Profiles.PastStep

/-! # Delayed observations from earlier origins -/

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

/-- Reduction by an integer change of origin.
Either direction in the search gives an integer power of the
same invertible step. -/
theorem reduce_origin (z : (X × (ℕ → ι)) × ℝ) :
    ∃ j : ℤ, V.D.reduce z = V.D.atOrigin j z := by
  unfold Suspension.reduce
  classical
  generalize Nat.find (V.D.hit z) = n
  unfold Suspension.candidate
  split
  · exact ⟨n,by simp [Suspension.atOrigin,Equiv.Perm.coe_pow]⟩
  exact ⟨-(n : ℤ),by
    simp only [Suspension.atOrigin,zpow_neg,zpow_natCast,← inv_pow,Equiv.Perm.coe_pow]
    rfl⟩

/-- Reindexing after reduction.
Changing the origin permutes the integer indices of the series. -/
theorem periodize_reduce (k : (X × (ℕ → ι)) × ℝ → ℝ) (z : (X × (ℕ → ι)) × ℝ) :
    V.periodize k (V.D.reduce z) = V.periodize k z := by
  obtain ⟨j,hj⟩ := V.reduce_origin z
  simp only [hj,periodize,← V.D.origin_add]
  exact (Equiv.addRight j).tsum_eq (fun i => k (V.D.atOrigin i z))

/-- Backward step coordinates.
A common full set of base points suffices for every starting
height. The departure roof is added at each inverse step. -/
theorem inverse_origins (n : ℕ) :
    ∀ᵐ p ∂V.E.m, ∀ s : ℝ, V.D.step.symm^[n] (p,s) =
      ((backward T.B)^[n] p,s + preceding (T := T) n p) := by
  induction n with
  | zero => exact .of_forall fun p s => by simp [preceding,elapsed]
  | succ n ih =>
    filter_upwards [V.backward_eq,V.E.inverse_preserves.quasiMeasurePreserving.ae V.roof_eq,
      V.E.inverse_preserves.quasiMeasurePreserving.ae ih] with p hp hr hu
    intro s
    rw [iterate_succ_apply,iterate_succ_apply]
    change V.D.step.symm^[n] (V.D.R.symm p,s + V.D.r (V.D.R.symm p)) = _
    rw [hp,hr,hu]
    simp only [preceding,elapsed,add_assoc]

/-- Only earlier origins.
Once the starting height lies strictly below the support,
all nonnegative indices have zero contribution. -/
theorem negative_origins (hs : ∀ x s, v x s ≠ 0 → |s| ≤ L)
    (p : X × (ℕ → ι)) {a : ℝ} (ha : a < -L) :
    V.periodize (fun z => v z.1.1 z.2) (p,a) =
      ∑' n : ℕ, v (V.D.step.symm^[n+1] (p,a)).1.1 (V.D.step.symm^[n+1] (p,a)).2 := by
  have ht : StrictAnti (fun i => (V.D.atOrigin i (p,a)).2) := by
    apply strictAnti_int_of_succ_lt
    intro i
    rw [V.D.origin_next]
    exact sub_lt_self _ (V.D.positive.trans_le (V.D.lower _))
  have hu : Function.support (fun i => v (V.D.atOrigin i (p,a)).1.1
      (V.D.atOrigin i (p,a)).2) ⊆ Set.range Int.negSucc := by
    rintro i hi
    cases i with
    | negSucc n => exact ⟨n,rfl⟩
    | ofNat n =>
      have he := ht.antitone (show (0:ℤ) ≤ (n:ℤ) by omega)
      simp only [Suspension.atOrigin,zpow_zero,Equiv.Perm.one_apply] at he
      exact False.elim (ha.not_ge ((abs_le.mp (hs _ _ hi)).1.trans he))
  have hn : Function.Injective Int.negSucc := fun i j h => by omega
  refine (hn.tsum_eq hu).symm.trans ?_
  apply tsum_congr
  intro n
  rw [show Int.negSucc n = -((↑(n+1 : ℕ)) : ℤ) by omega]
  simp only [Suspension.atOrigin,zpow_neg,zpow_natCast,← inv_pow,Equiv.Perm.coe_pow]
  rfl

/-- Delayed sum. The inverse branches and
their stable times specify the formula at every base point. -/
def delayedSum (T : YoungStructure ψ X Y ι) (v : X → ℝ → ℝ)
    (D : ℝ) (p : X × (ℕ → ι)) (s : ℝ) : ℝ :=
  ∑' n : ℕ, v ((backward T.B)^[n+1] p).1 (s-D + preceding (T := T) (n+1) p)

/-- Measurability of the delayed sum.
Compose the profile with each inverse return and translated height. -/
theorem measurable_delayedSum (hm : Measurable (uncurry v)) (D : ℝ) :
    Measurable (uncurry (delayedSum T v D)) := by
  let _ := T.countable
  let _ := T.symbols
  apply Measurable.tsum
  intro n
  have hb := (measurable_backward T.strips.inverse).iterate (n+1)
  exact hm.comp ((measurable_fst.comp (hb.comp measurable_fst)).prodMk
    ((measurable_snd.sub measurable_const).add
      ((measurable_preceding (T := T) (n+1)).comp measurable_fst)))

/-- Delayed input formula.
The full set is independent of the delay, height and profile.
Reduction first translates the starting height by the negative delay. -/
theorem towerInput_delayed :
    ∀ᵐ p ∂V.E.m, ∀ (v : X → ℝ → ℝ) (L : ℝ),
      (∀ x s, v x s ≠ 0 → |s| ≤ L) → ∀ s D : ℝ, s-D < -L →
      V.towerInput v (V.D.flow.act (-D) (V.D.reduce (p,s))) =
        (∫ x, T.B.timeS x ∂T.ν) * delayedSum T v D p s := by
  filter_upwards [ae_all_iff.mpr V.inverse_origins] with p hp
  intro v L hs s D hd
  rw [← V.D.advance_reduce,show -D+s = s-D by ring,towerInput,V.periodize_reduce,
    V.negative_origins hs p hd]
  simp only [delayedSum,hp]

end
end Flows.Framework.YoungStructure.Realization
