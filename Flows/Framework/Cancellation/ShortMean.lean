module

public import Flows.Framework.Cancellation.ShortVariation

/-! # Future regularity after stable transfer -/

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

/-- Mean over the past marginal.
Subtract the terminal shift and integrate the density against
the fixed marginal, independently of the future. -/
theorem shortFiber_mean (v : X → ℝ → ℝ) (n : ℕ) (p : ℕ → ι) (x : X) (s : ℝ) :
    (∫ y, V.shortFiber v n p x y s ∂V.E.m.snd) =
      V.atUnstable (V.stableTransfer n v) (x,p) s := by
  unfold atUnstable stableTransfer stableMean
  rw [V.conditional_formula]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [shortFiber,shortOrigin,stableReturn,sub_sub_eq_add_sub]
  congr 2
  ring

/-- Integrability at almost every height.
The unweighted height bound is uniform in the preceding time. -/
theorem shortFiber_integrable (hv : EntryEstimates T v γ C r)
    (n : ℕ) (p : ℕ → ι) (x : X) :
    ∀ᵐ s ∂(volume : Measure ℝ), Integrable (fun y => V.shortFiber v n p x y s) V.E.m.snd := by
  let _ : IsFiniteMeasure V.E.m.snd := ⟨V.E.mass.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨L,hL,hl⟩ := V.E.bounds
  have hb (y) : HeightBound (V.shortFiber v n p x y) (L*C) := by
    have hu := hv.height ((backward T.B)^[n] (x,y)).1
    have hw : |V.E.H x y| ≤ L := by
      rw [abs_of_pos ((inv_pos.mpr hL).trans_le (hl x y).1)]
      exact (hl x y).2
    exact (hu.scale (mul_le_mul_of_nonneg_right hw hu.1)).translated
      (a := V.shortOrigin n p x y) (Eventually.of_forall fun _ => rfl)
  have hm := V.measurable_shortFiber hv.measurable n p x
  have hi := (HeightBound.family_square V.E.mass hm hb).1
  filter_upwards [hi.prod_left_ae] with s hs
  have he : Measurable (fun y => V.shortFiber v n p x y s) :=
    hm.comp (measurable_id.prodMk measurable_const)
  exact ((memLp_two_iff_integrable_sq he.aestronglyMeasurable).mpr hs).integrable (by norm_num)

/-- Mean of the two-future difference.
At fixed terminal past use the past marginal for both futures.
The subtraction under the integral holds at almost every height. -/
theorem shortFiber_sub (hv : EntryEstimates T v γ C r)
    (n : ℕ) (p : ℕ → ι) (x z : X) :
    let U := V.atUnstable (V.stableTransfer n v)
    (fun s => ∫ y, V.shortFiber v n p x y s - V.shortFiber v n p z y s ∂V.E.m.snd)
      =ᵐ[volume] fun s => U (x,p) s - U (z,p) s := by
  intro U
  filter_upwards [V.shortFiber_integrable hv n p x,V.shortFiber_integrable hv n p z]
    with s hx hz
  rw [integral_sub hx hz,V.shortFiber_mean,V.shortFiber_mean]

/-- Hölder estimate after integration.
Take the conditional moment at the first future and transfer
the squared bound to the common past marginal. -/
theorem short_variation (hc : 0 ≤ C) (ha : 0 ≤ a) (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {r L : ℝ} {v : X → ℝ → ℝ}, EntryEstimates T v γ C r →
      0 < r → r ≤ 1 → ∀ (n : ℕ) (p : ℕ → ι) (x z : X),
      V.moment (2*a) n x ≤ ENNReal.ofReal (Real.exp (L*(2*a)*n)) →
      let U := V.atUnstable (V.stableTransfer n v)
      WeightedHeight (fun s => U (x,p) s - U (z,p) s) a 0
        (Real.exp (L*a*n)*(D/r)*dist x z ^ γ) := by
  obtain ⟨K,hK,hf⟩ := V.shortFiber_weight hc ha hg hz
  obtain ⟨J,hJ,hj⟩ := V.preceding_past_square
  refine ⟨J*K,by positivity,?_⟩
  intro r L v hv hr hr' n p x z hm U
  let F := fun y s => V.shortFiber v n p x y s - V.shortFiber v n p z y s
  have hu : Measurable (uncurry F) := (V.measurable_shortFiber hv.measurable n p x).sub
    (V.measurable_shortFiber hv.measurable n p z)
  obtain ⟨_,hi,hs⟩ := hj hm (K/r*dist x z ^ γ)
  have he := WeightedHeight.variable_mean V.E.mass hu (hf hv hr hr' n p x z) hi
    (by positivity) hs
  rw [show Real.exp (L*a*n)*(J*K/r)*dist x z ^ γ =
    J * (Real.exp (L*a*n)*(K/r*dist x z ^ γ)) by ring]
  exact he.congr (V.shortFiber_sub hv n p x z)

end
end Flows.Framework.YoungStructure.Realization
