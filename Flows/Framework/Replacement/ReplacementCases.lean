module

public import Flows.Framework.Replacement.ReplacementBounds

/-! # The positive indices and the common delay at index zero -/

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
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}


/-- Positive-index input.
The scale is the negative logarithm of the dyadic width.
The comparison starts immediately. -/
def ShortInput (w : Profile X Y) (γ : ℝ) : Prop :=
  ∃ a C c Q₀ : ℝ, 0 < a ∧ 0 < C ∧ 0 < c ∧ ∀ Q ≥ Q₀, AdmissibleScale Q →
    ∀ j : ℕ, 1 ≤ j → ∀ u : Profile X Y, u.Amplitude γ 1 →
      let q := Q + j*Real.log 2
      ∃ v, V.StableBounds a C γ q v ∧
        (∫ p, heightSize (V.atUnstable v p) ∂V.E.m) ≤ C*Real.exp (-c*q) ∧
        V.Compares u w Q j 0 C c q v

/-- Delayed input.
At each initial scale the same family works for every larger scale.
The choice of delay precedes the choice of unit amplitude. -/
def DelayedInput (w : Profile X Y) (γ : ℝ) : Prop :=
  ∃ a C c Q₀ D₀ : ℝ, 0 < a ∧ 0 < C ∧ 0 < c ∧ 0 ≤ D₀ ∧ ∀ Q ≥ Q₀, AdmissibleScale Q →
    ∃ f : ℝ → Profile X Y → X → ℝ → ℝ,
      (∀ D ≥ D₀, ∀ u : Profile X Y, u.Amplitude γ 1 →
        V.StableBounds a C γ Q (f D u) ∧ V.Compares u w Q 0 D C c Q (f D u)) ∧
      ∀ S ≥ Q, ∃ D ≥ D₀, ∀ u : Profile X Y, u.Amplitude γ 1 →
        Integrable (fun p => uncurry (f D u) p ^ 2) (T.ν.prod volume) ∧
        (∫ p, uncurry (f D u) p ^ 2 ∂T.ν.prod volume) ≤ Real.exp (-S)^2

/-- Replacement for a single input.
The weighted estimates may be given at a smaller scale.
Integrated smallness must already hold at the target scale. -/
theorem replacement_at {A B b r : ℝ} {j : ℕ}
    (hw : w.Reference) (hC : 0 < C) (hc : 0 < c) (hA : C ≤ A)
    (hB : B ≤ a) (hb : b ≤ c) (hq : 0 ≤ q) (hr : q ≤ r)
    (hf : V.StableBounds a C γ q v)
    (hi : (∫ p, heightSize (V.atUnstable v p) ∂V.E.m) ≤ A*Real.exp (-b*r))
    (he : V.Compares u w Q j D C c q v) :
    ∃ I, V.StableReady B A b γ r I ∧ (∀ t, I t (fun _ => 1) = 0) ∧
      ∀ g, UnitLip g → ∀ t : ℝ, D ≤ t →
        |u.centered w ψ T.u T.ν Q j t g - I (t-D) g| ≤ A*Real.exp (A*r-b*(t-D)) := by
  obtain ⟨hm,hf',hg,hd⟩ := hf.enlarge hC.le hA hq hr hB
  exact ⟨V.stableObservation v,⟨v,rfl,hm,hi,hf',hg,hd⟩,
    V.stable_mass_zero hw hc j he,fun g h t ht =>
      (he g h t ht).trans (replacement_le hC.le hA hq hr hb (sub_nonneg.mpr ht))⟩

end
end Flows.Framework.YoungStructure.Realization
