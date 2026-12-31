module

public import Flows.Framework.Replacement.CutoffBounds
public import Flows.Framework.Replacement.DelayedRegular
public import Flows.Framework.Cancellation.StableDisintegration

/-! # The delayed profile at stable heights -/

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
variable {χ : ℝ → ℝ} {K : ℝ}
variable {R : ℝ}

/-- Arrival density.
Use stable height in the delayed sum and unstable height
in the cutoff at the same point. -/
def arrival (χ : ℝ → ℝ) (v : X → ℝ → ℝ) (D : ℝ) (p : X × (ℕ → ι)) (s : ℝ) :=
  V.cutoff χ p.2 (V.unstableHeight (p,s)) * delayedSum T v D p s

/-- Delayed profile.
At fixed future and height integrate in the past against
the conditional measure at that future. -/
def delayedProfile (χ : ℝ → ℝ) (v : X → ℝ → ℝ) (D : ℝ) :=
  V.stableMean (V.arrival χ v D)

/-- Measurability of the arrival density.
The change of height uses the projected past. -/
theorem measurable_arrival (hk : Smoothing χ K) (hv : Measurable (uncurry v)) (D : ℝ) :
    Measurable (uncurry (V.arrival χ v D)) := by
  have hs : Measurable (fun z : (X × (ℕ → ι)) × ℝ => T.B.shift z.1.1 (V.π z.1.2)) :=
    T.shift.comp ((measurable_fst.comp measurable_fst).prodMk
    (V.measurable.comp (measurable_snd.comp measurable_fst)))
  exact ((V.measurable_cutoff hk).comp ((measurable_snd.comp measurable_fst).prodMk
    (measurable_snd.add hs))).mul (measurable_delayedSum hv D)

/-- Measurability after averaging.
The stable average keeps the height as a parameter. -/
theorem measurable_delayedProfile (hk : Smoothing χ K) (hv : Measurable (uncurry v)) (D : ℝ) :
    Measurable (uncurry (V.delayedProfile χ v D)) :=
  V.measurable_stableMean (V.measurable_arrival hk hv D)

/-- Height support.
Large negative heights require a long preceding unstable return. -/
theorem arrival_support (hk : Smoothing χ K) (hr : ∀ x y, |T.B.shift x y| ≤ R)
    (p : X × (ℕ → ι)) (s : ℝ) (hs : V.arrival χ v D p s ≠ 0) :
    |s| ≤ V.previousTime p.2 + (R+1) ∧ s ≤ R+1 := by
  have hu := V.cutoff_support hk p.2 _ (left_ne_zero_of_mul hs)
  have ha := abs_le.mp (hr p.1 (V.π p.2))
  have hp : 0 ≤ V.previousTime p.2 := T.positive.le.trans (T.lowerU _ _)
  simp only [unstableHeight] at hu
  rw [abs_le]
  exact ⟨⟨by linarith [hu.1,ha.2],by linarith [hu.2,ha.1]⟩,by linarith [hu.2,ha.1]⟩

/-- Identification with the translated input.
The support of the cutoff places the translated height strictly
below all nonnegative origins. -/
theorem arrival_eq (hk : Smoothing χ K) (hr : ∀ x y, |T.B.shift x y| ≤ R)
    (hs : ∀ x s, v x s ≠ 0 → |s| ≤ L) (hd : L+R+2 ≤ D) :
    ∀ᵐ p ∂V.E.m, ∀ s : ℝ,
      (∫ x, T.B.timeS x ∂T.ν) * V.arrival χ v D p s =
      V.cutoff χ p.2 (V.unstableHeight (p,s)) *
        V.towerInput v (V.D.flow.act (-D) (V.D.reduce (p,s))) := by
  filter_upwards [V.towerInput_delayed] with p hp
  intro s
  rw [arrival,mul_left_comm]
  by_cases h : V.cutoff χ p.2 (V.unstableHeight (p,s)) = 0
  · rw [h,zero_mul,zero_mul]
  have hu := (V.cutoff_support hk p.2 _ h).2
  unfold unstableHeight at hu
  rw [hp v L hs s D (by linarith [(abs_le.mp (hr p.1 (V.π p.2))).1])]

end
end Flows.Framework.YoungStructure.Realization
