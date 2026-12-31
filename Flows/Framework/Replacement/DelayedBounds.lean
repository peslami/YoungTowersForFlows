module

public import Flows.Framework.Replacement.ArrivalCost
public import Flows.Framework.Cancellation.ShortReplacement
public import Flows.Framework.Replacement.DelayEntry
public import Flows.Framework.Replacement.DecayShift
public import Flows.Framework.Eigenfunctions.NoEigen

/-! # Replacement at index zero and centered decay -/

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
variable {A c R : ℝ} {U W : X × (ℕ → ι) → ℝ → ℝ}
open Recovery
open Real
variable {a d P : ℝ}
variable {w : Profile X Y} {Q C : ℝ}

/-- Lemma 7.5 (Replacement at every sufficiently large delay).
All constants are fixed before choosing the scale, delay
and unit amplitude. The two errors use the remaining time. -/
theorem delayed_bounds (ht : T.ExponentialTail) (hk : Smoothing χ K)
    (hw : w.Reference) (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    ∃ a C c D₀ : ℝ, 0 < a ∧ 0 < C ∧ 0 < c ∧ 0 ≤ D₀ ∧
      ∀ Q : ℝ, 0 ≤ Q → ∀ D ≥ D₀, ∀ u : Profile X Y, u.Amplitude γ 1 →
        let f := V.delayedProfile χ (T.entry u w Q 0) D
        V.StableBounds a C γ Q f ∧ V.Compares u w Q 0 D C c Q f := by
  let _ := T.phase_borel
  obtain ⟨R,hR⟩ := T.bounded
  have hr : ∀ x y, |T.B.shift x y| ≤ |R| := fun x y => (hR x y).trans (le_abs_self _)
  obtain ⟨L,B,hL,hB,hv⟩ := V.delay_entry hw
  obtain ⟨A,d,hA,hd,hu⟩ := V.delayedProfile_decay ht hk L
  obtain ⟨J,hJ,hj⟩ := V.decay_stable hd
  obtain ⟨N,hN,hn⟩ := V.arrival_slices hk L
  obtain ⟨E,b,hE,hb,he⟩ := V.arrival_error ht (show 0 ≤ |R|+1 by positivity)
  obtain ⟨F,r,hF,hr',hf⟩ := V.entry_decay ht w
  let P := 2+N*B*E
  have hp : 0 < P := by unfold P; positivity
  obtain ⟨C,c,hC,hc,hh⟩ := short_combine hF hp hr' hb
  let H := C+2+J*A*B
  have hH : 0 < H := by unfold H; positivity
  have h₂ : 2 ≤ H := by unfold H; linarith [show 0 ≤ J*A*B by positivity]
  refine ⟨d/2,H,c,L+|R|+2,half_pos hd,hH,hc,by linarith [abs_nonneg R],?_⟩
  intro Q hq D hD u hunit f
  let v := T.entry u w Q 0
  obtain ⟨hm,hs,hreg,_⟩ := hv γ hg hz Q hq u hunit
  have hsize := hn v γ _ hs hreg (by positivity) hg hz D
  refine ⟨hj hg hz (by positivity) (hu v γ _ hm hs hreg (by positivity) hg hz D) ?_,?_⟩
  · rw [← mul_assoc A,← mul_assoc J]
    exact mul_le_mul (by unfold H; linarith) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right h₂ hq)) (exp_pos _).le hH.le
  intro g hgl t hdt
  have ht' := sub_nonneg.mpr hdt
  have hi := V.integrable_arrival ht hk hm hs hreg (by positivity) hg hz D
  have herr := he (V.measurable_arrival hk hm D) hi (by positivity) hsize.size
    (V.arrival_support hk hr) g hgl (t-D)
  have hgb (x) : |g x| ≤ 1 := by simpa using hgl.control.bound x
  rw [V.arrival_observe hk hr hs hD hm (T.entry_integrable u w Q 0) hi
    (hgl.control.continuous zero_lt_one).measurable hgb t] at herr
  refine (hh Q (t-D) _ (V.stableObservation v t g) _ hq ht' ?_ ?_).trans
    (replacement_le hC.le (by unfold H; linarith [show 0 ≤ J*A*B by positivity]) hq
      le_rfl le_rfl ht')
  · exact (hf Q hq γ u hunit 0 g hgl t).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by have hD₀ : 0 ≤ D := by linarith [abs_nonneg R]
                          nlinarith)) hF.le)
  refine herr.trans ?_
  rw [show N*(B*exp (2*Q))*E*exp (-b*(t-D)) =
    N*B*E*exp (2*Q-b*(t-D)) by rw [sub_eq_add_neg (2*Q),exp_add,neg_mul]; ring]
  exact mul_le_mul (by unfold P; linarith) (exp_le_exp.mpr (sub_le_sub
    (mul_le_mul_of_nonneg_right (show 2 ≤ P by unfold P; linarith [show 0 ≤ N*B*E by positivity]) hq) le_rfl)) (exp_pos _).le hp.le

/-- The delayed input.
Choose the smoothing function once. The comparison holds
for every delay beyond the threshold used in the pairing. -/
theorem delayed_input (ht : T.ExponentialTail)
    (he : V.D.flow.EigenConstants V.towerMeasure V.tower_preserves)
    (hw : w.Reference) (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    V.DelayedInput w γ := by
  obtain ⟨χ,_,hk⟩ := smoothing_exists
  obtain ⟨a,C,c,D₀,ha,hC,hc,hD,h⟩ := V.delayed_bounds ht hk hw hg hz
  refine ⟨a,C,c,0,D₀,ha,hC,hc,hD,?_⟩
  intro Q hq _
  exact ⟨fun D u => V.delayedProfile χ (T.entry u w Q 0) D,h Q hq,
    V.delay_entry_uniform ht he hk hw hg hz hq D₀⟩

/-- Centered decay at a fixed reference.
Combine the positive indices with the common delay at index zero.
The tower eigenfunction criterion follows from the box conditions. -/
theorem centered_decay {Z : Set X} {γ₁ b β α : ℝ} (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H D c γ₁ b β α)
    (ht : T.ExponentialTail) (hw : w.Reference) : T.CenteredDecay := by
  apply V.centered_of_delayed H hD ht hw
  intro γ hg hz
  exact V.delayed_input ht (V.no_eigen H hD).2.1 hw hg (by linarith)

end
end Flows.Framework.YoungStructure.Realization
