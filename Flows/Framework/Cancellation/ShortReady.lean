module

public import Flows.Framework.Cancellation.ShortStable

/-! # Ready profiles at positive indices -/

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
variable {r A : ℝ}

variable {Z : Set X} {γ₁ b β α : ℝ}

/-- Readiness after the common return count.
The same choice of the number of returns gives the small integral,
the weighted height estimates and the future Hölder bound for
every unit amplitude at this positive index. -/
theorem short_ready (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H D c γ₁ b β α)
    (ht : T.ExponentialTail) (hw : w.Reference) (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    ∃ a K δ Q₀ : ℝ, 0 < a ∧ 0 < K ∧ 0 < δ ∧ ∀ Q ≥ Q₀, AdmissibleScale Q →
      ∀ j : ℕ, 1 ≤ j → let q := Q+j*Real.log 2
      ∃ n : ℕ, 1 ≤ n ∧ (n:ℝ) ≤ K*q ∧ ∀ u : Profile X Y, u.Amplitude γ 1 →
        let U := V.stableTransfer n (T.entry u w Q j)
        V.StableBounds a K γ q U ∧
        Integrable (fun p => heightSize (V.atUnstable U p)) V.E.m ∧
        (∫ p, heightSize (V.atUnstable U p) ∂V.E.m) ≤ K*Real.exp (-δ*q) := by
  obtain ⟨B,δ,Q₀,hB,hδ,hc⟩ := V.cancellation_scale H hD hw hg hz
  obtain ⟨C,hC,hentry⟩ := cancellation_entry T hw
  obtain ⟨a,L,ha,hL,hs⟩ := V.short_stable ht (zero_le_one.trans hC) hB.le hg hz
  refine ⟨a,max B L,δ,Q₀,ha,hB.trans_le (le_max_left _ _),hδ,?_⟩
  intro Q hQ hA j hj q
  have hp : 0 ≤ Q := by linarith [hA.1]
  have hq : 0 ≤ q := by unfold q; positivity
  obtain ⟨n,hn,hn',hu⟩ := hc Q hQ hA j hj
  refine ⟨n,hn,hn'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq),?_⟩
  intro u h U
  have hv := hentry γ hg hz u h Q hp j
  rw [dyadicWidth_exp] at hv
  obtain ⟨hi,hm⟩ := V.short_norm hv n
  exact ⟨(hs q hq n hn' hv).enlarge hL.le (le_max_right _ _) hq le_rfl le_rfl,hi,
    hm.trans ((hu u h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))⟩

end
end Flows.Framework.YoungStructure.Realization
