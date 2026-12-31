module

public import Flows.Framework.Recovery.WeightedRecovery

/-! # Recovery of a ready stable profile -/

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
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}

/-- Stable observation.
Use the joint measure on future and symbolic past, and Lebesgue
measure in height over the stable origin. -/
def stableObservation (u : X → ℝ → ℝ) (t : ℝ) (g : M → ℝ) :=
  ∫ p, ∫ s, u p.1 s * g (ψ.act (t+s) (T.b (p.1,V.π p.2))) ∂volume ∂V.E.m

/-- Change of origin.
At unstable height s subtract the origin shift to obtain stable height. -/
def atUnstable (u : X → ℝ → ℝ) (p : X × (ℕ → ι)) (s : ℝ) :=
  u p.1 (s - T.B.shift p.1 (V.π p.2))

/-- Measurable change of origin.
The symbolic past enters through its measurable projection. -/
theorem measurable_atUnstable {u : X → ℝ → ℝ} (hm : Measurable (uncurry u)) :
    Measurable (uncurry (V.atUnstable u)) :=
  hm.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_snd.sub (T.shift.comp ((measurable_fst.comp measurable_fst).prodMk
      (V.measurable.comp (measurable_snd.comp measurable_fst))))))

/-- Observation identity.
Translate Lebesgue measure separately on each height line.
The signed observation time remains unchanged. -/
theorem stable_eq_joint (u : X → ℝ → ℝ) (t : ℝ) (g : M → ℝ) :
    V.stableObservation u t g = V.jointObservation (V.atUnstable u) t g := by
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  simp only [atUnstable,T.origin,← ψ.add]
  rw [← integral_sub_right_eq_self (fun s => u p.1 s * g (ψ.act
    (t+s+T.B.shift p.1 (V.π p.2)) (T.u (p.1,V.π p.2)))) (T.B.shift p.1 (V.π p.2))]
  simp only [add_assoc,sub_add_cancel]

/-- Ready stable profile.
The profile depends on the future and height. Test its size,
height derivative and future regularity after the change of origin. -/
def StableReady (a C c γ q : ℝ) (I : ℝ → (M → ℝ) → ℝ) : Prop :=
  ∃ u : X → ℝ → ℝ, I = V.stableObservation u ∧ Measurable (uncurry u) ∧
    (∫ p, heightSize (V.atUnstable u p) ∂V.E.m) ≤ C*Real.exp (-c*q) ∧
    (∀ x y, WeightedHeight (V.atUnstable u (x,y)) a 0 (C*Real.exp (C*q))) ∧
    (∀ x y, ∃ h : SobolevLine (V.atUnstable u (x,y)),
      WeightedHeight (deriv h.value) a 0 (C*Real.exp (C*q))) ∧
    (∀ x z y, WeightedHeight (fun s => V.atUnstable u (x,y) s - V.atUnstable u (z,y) s)
      a 0 (C*Real.exp (C*q)*dist x z ^ γ))

/-- Lemma 8.1 (Recovery of stable profiles).
The separate bounds on value and derivative follow from the
bound on their sum. Recovery uses one family for all signed
times and bounded measurable observables. -/
theorem recovery_of_stable {C c γ : ℝ} (ht : T.ExponentialTail)
    (ha : 0 < a) (hC : 0 < C) (hc : 0 < c) (hγ : 0 < γ) :
    V.RecoveryInput (V.StableReady a C c γ) := by
  obtain ⟨D,d,hD,hd,he⟩ := V.recovery_of_weighted ht ha hC hc hγ
  refine ⟨D,d,hD,hd,fun q hq I hI => ?_⟩
  obtain ⟨u,rfl,hm,hi,hw,hg,hz⟩ := hI
  exact he q hq _ ⟨V.atUnstable u,fun t g _ _ _ => V.stable_eq_joint u t g,
    V.measurable_atUnstable hm,hi,hw,hg,hz⟩

end
end Flows.Framework.YoungStructure.Realization
