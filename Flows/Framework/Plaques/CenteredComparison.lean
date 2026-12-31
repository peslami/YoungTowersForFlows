module

public import Flows.Framework.Plaques.CenteredEstimate

/-! # Summation of centered window bounds -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology

variable [MeasurableSpace Y] [MeasurableSpace M] {ψ : BorelFlow M} {o : X × Y → M}
    {ν : Measure X} {g : M → ℝ}
variable [MetricSpace X] [MetricSpace M] [BorelSpace M] {w : Profile X Y}
    {C c ξ t : ℝ}

namespace CenteredEstimate

/-- Comparison with the smoothed reference.
The regularity gain dominates the index growth. Bound each ordered
partial sum before passing to the observation limit. -/
theorem comparison (h : CenteredEstimate w ψ o ν (α/2) ξ Q C c) (hw : w.Reference)
    (hx : 0 ≤ ξ) (hx' : ξ ≤ α/4) (ha : 0 < α) (hr : 1 ≤ R)
    (ho : Measurable o) (hn : ν univ = 1) (hd : ∀ x z : X, dist x z ≤ 1) :
    ∃ P : ℝ, 0 < P ∧ ∀ (u : Profile X Y) K, u.Regular K α R → ∀ g, UnitLip g →
      ∀ t : ℝ, |u.observe ψ o ν t g - u.mass ν * (w.output Q 0).observe ψ o ν t g| ≤
        P*K*Real.exp (-c*t) := by
  obtain ⟨D,hD,hs⟩ := h.radius hw hx ho hn (show 1 ≤ R+1 by linarith)
  let f (i : ℕ) := ((2:ℝ)⁻¹ ^ i) ^ (α/2) * 2 ^ (ξ*i)
  have hf : Summable f := scale_summable ha hx'
  have hp : 0 < ∑' i, f i := hf.tsum_pos (fun i => by unfold f; positivity) 0
    (by unfold f; positivity)
  refine ⟨2*D*(∑' i, f i),by positivity,fun u K hu g hg t => ?_⟩
  have hk := hu.constant
  have he := u.centered_series w ψ ho hn t (hg.control.continuous one_pos).measurable
    (L := 1) (fun p => by simpa only [Real.norm_eq_abs] using hg.control.bound p) h.scale
  apply le_of_tendsto he.abs
  refine Eventually.of_forall fun n => ?_
  let E := 2*D*K*Real.exp (-c*t)
  have hE : 0 < E := by unfold E; positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans (b := (∑ i ∈ Finset.range (n+1), f i)*E) ?_ ?_)
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨a,_,hu',eq⟩ := hu.scale_amplitude hd h.scale i
    rw [eq,Profile.centered_scale,abs_mul,abs_of_pos (by positivity : 0 < 2*K*((2:ℝ)⁻¹ ^ i) ^ (α/2))]
    refine (mul_le_mul_of_nonneg_left (hs i a hu' g hg t) (by positivity)).trans_eq ?_
    unfold f E
    ring
  · refine (mul_le_mul_of_nonneg_right (hf.sum_le_tsum _ (fun i _ => by unfold f; positivity))
      hE.le).trans_eq ?_
    unfold E
    ring

omit [MeasurableSpace Y] [BorelSpace M] in
/-- Short shifts of the smoothed reference.
Only the zero index is needed, so there is no index loss. -/
theorem short (h : CenteredEstimate w ψ o ν γ ξ Q C c) (hw : w.Reference)
    (hn : ν univ = 1) :
    ∃ P : ℝ, 0 < P ∧ ∀ g, UnitLip g → ∀ t b : ℝ, 0 ≤ t → 0 ≤ b → b ≤ 1/2 →
      |(w.output Q 0).observe ψ o ν (t+b) g - (w.output Q 0).observe ψ o ν t g| ≤
        P*Real.exp (-c*t) := by
  obtain ⟨K,hk,hu⟩ := hw.units
  refine ⟨K*C,mul_pos hk h.constant,fun g hg t b ht hb hb' => ?_⟩
  rw [hw.step hn hk,abs_mul,abs_of_pos hk,mul_assoc]
  have he := h.bound 0 _ (hu b (by rwa [abs_of_nonneg hb]) γ) g hg t ht
  exact mul_le_mul_of_nonneg_left (by simpa using he) hk.le

end CenteredEstimate
end
end Flows.Framework
