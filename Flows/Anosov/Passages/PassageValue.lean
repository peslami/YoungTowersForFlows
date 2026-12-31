module

public import Flows.Anosov.Passages.PassageOperations

/-! # Regularity of both mixed derivatives -/

@[expose] public section
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage.Mixed
open Charts
variable {p : ℝ × ℝ} {u v a b : ℝ × ℝ → ℝ} {η : ℝ}

/-- Common mixed derivative.
Require the two orders of differentiation with the same value. -/
def Both (v k : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  ∀ᶠ z in 𝓝 p, HasDerivAt (fun t => dy v (t,z.2)) (k z) z.1 ∧
    HasDerivAt (fun t => dx v (z.1,t)) (k z) z.2

/-- Persistence of the slope equations.
Restrict to a neighborhood of transversality. -/
theorem Slopes.near (h : Slopes u v a b p.1 p.2) :
    ∀ᶠ z in 𝓝 p, Slopes u v a b z.1 z.2 := by
  have ht := (continuousAt_const (y := (1:ℝ))).sub
    (h.unstable.continuousAt.mul h.stable.continuousAt)
  filter_upwards [h.first.eventually (by simp),h.second.eventually (by simp),
    h.stable.eventually (by simp),h.unstable.eventually (by simp),
    ht.eventually_ne h.transverse,eventually_eventually_nhds.mpr h.vertical,
    eventually_eventually_nhds.mpr h.horizontal] with z hu hv ha hb hn hs ht
  exact ⟨hu,hv,ha,hb,hn,hs,ht⟩

/-- Mixed partials of the second component.
Use the equality proved from the slope equations. -/
theorem Slopes.both (h : Slopes u v a b p.1 p.2) : Both v (value u v a b) p :=
  h.near.mono fun _ hz => hz.equal

/-- Hölder bound for the second component.
Apply the local estimates to the explicit formula. -/
theorem Slopes.regular (h : Slopes u v a b p.1 p.2)
    (hu : HolderDerivative η u p) (hv : HolderDerivative η v p)
    (ha : HolderDerivative η a p) (hb : HolderDerivative η b p)
    (he : 0 ≤ η) (he' : η ≤ 1) :
    Both v (value u v a b) p ∧ Local η (value u v a b) p := by
  have hf := Local.of_one ha.1 he he'
  have hg := Local.of_one hb.1 he he'
  have h₀ : Local η (dx u) p := Local.directional hu _
  have h₁ : Local η (dy v) p := Local.directional hv _
  have h₂ : Local η (dx a) p := Local.directional ha _
  have h₃ : Local η (dy b) p := Local.directional hb _
  exact ⟨h.both,((h₃.mul h₀).add ((hg.mul h₂).mul h₁)).div
    ((Local.constant 1).sub (hg.mul hf)) h.transverse⟩

/-- First component formula.
Differentiate the stable slope equation horizontally. -/
def firstValue (u v a b : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  dx a z*dy v z + a z*value u v a b z

/-- Mixed partials of the first component.
Combine the exchanged identity with differentiation of the slope relation. -/
theorem Slopes.first_both (h : Slopes u v a b p.1 p.2) :
    Both u (firstValue u v a b) p := by
  filter_upwards [h.near] with z hz
  constructor
  · have ht : Tendsto (fun t => (t,z.2)) (𝓝 z.1) (𝓝 z) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hh : (fun t => dy u (t,z.2)) =ᶠ[𝓝 z.1]
        (fun t => a (t,z.2)) * fun t => dy v (t,z.2) :=
      ht.eventually hz.vertical
    exact ((partials hz.stable).1.mul hz.second_mixed).congr_of_eventuallyEq hh
  convert hz.first_mixed using 1
  have hn : 1 - b z * a z ≠ 0 := hz.transverse
  simp only [firstValue, value, Prod.mk.eta]
  rw [eq_div_iff hn, add_mul, mul_assoc (a z), div_mul_cancel₀ _ hn]
  ring

/-- Regularity of the two mixed derivatives.
Keep the common exponent in both formulas. -/
theorem Slopes.both_regular (h : Slopes u v a b p.1 p.2)
    (hu : HolderDerivative η u p) (hv : HolderDerivative η v p)
    (ha : HolderDerivative η a p) (hb : HolderDerivative η b p)
    (he : 0 ≤ η) (he' : η ≤ 1) :
    Both u (firstValue u v a b) p ∧ Local η (firstValue u v a b) p ∧
    Both v (value u v a b) p ∧ Local η (value u v a b) p := by
  have hr := h.regular hu hv ha hb he he'
  have h₁ : Local η (dy v) p := Local.directional hv _
  have h₂ : Local η (dx a) p := Local.directional ha _
  exact ⟨h.first_both,(h₂.mul h₁).add ((Local.of_one ha.1 he he').mul hr.2),hr⟩

end Flows.Anosov.Passage.Mixed
