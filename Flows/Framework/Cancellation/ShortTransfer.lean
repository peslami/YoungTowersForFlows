module

public import Flows.Framework.Cancellation.PrecedingSquare
public import Flows.Framework.Cancellation.WeightOrigin

/-! # Weighted Sobolev estimates after stable transfer -/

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
open ProbabilityTheory
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {α r : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω} [IsFiniteMeasure π₀]
    {p : Ω → (X × X) × (ℕ → ι)} {Λ : Ω → ℝ}
    {η β t γ₁ : ℝ}

open Boxes
variable {G : Boxes.Data X Y} {b ρ σ A : ℝ} {k : ℕ}
    {q : Measure ((X × X) × (ℕ → ι))}

open EndpointBounds


/-- Stable transfer on a fixed height line.
At fixed future integrate over the conditional measure on
pasts. The same exponential moment bounds the entry profile
and the derivative of its Sobolev representative. -/
theorem short_transfer {j n : ℕ} (hv : EntryEstimates T (T.entry u w Q j) γ C r)
    (hc : 0 ≤ C) (hr : 0 < r) (hr' : r ≤ 1) (ha : 0 < a)
    (x : X) (hm : V.moment (2*a) n x ≤ ENNReal.ofReal (Real.exp (L*(2*a)*n))) :
    let U := V.stableTransfer n (T.entry u w Q j) x
    let K := Real.exp (L*a*n) * (Real.exp (a*C)*(C/r))
    WeightedHeight U a 0 K ∧ ∃ h : SobolevLine U, WeightedHeight (deriv h.value) a 0 K := by
  intro U K
  let v := T.entry u w Q j
  let z := fun y => ((backward T.B)^[n] (x,y)).1
  let t := fun y => preceding (T := T) n (x,y)
  let F := fun y s => v (z y) (s+t y)
  let B := fun y => Real.exp (a*t y) * (Real.exp (a*C)*(C/r))
  have hf : Measurable (uncurry F) :=
    (hv.measurable.comp (V.return_projection n).measurable).comp
      (((measurable_const (a := x)).prodMk measurable_fst).prodMk measurable_snd)
  have hx (y) : WeightedHeight (F y) a 0 (B y) ∧
      ∃ h : SobolevLine (F y), WeightedHeight (deriv h.value) a 0 (B y) := by
    obtain ⟨h,he⟩ := entry_sobolev hv (z y)
    obtain ⟨hu,hd⟩ := hv.weighted ha.le (z y)
    have hg : Measurable (v (z y)) := hv.measurable.comp (measurable_const.prodMk measurable_id)
    have hu' := hu.relax hg le_rfl (mul_le_mul_of_nonneg_left
      (le_div_self hc hr hr') (Real.exp_pos _).le)
    rw [← he] at hd
    have hs := hu'.translate_zero hg ha.le (t y)
    have hj := h.translated_weight_zero hd ha.le (t y)
    rw [abs_of_nonneg (show 0 ≤ t y from preceding_nonneg n _)] at hs hj
    exact ⟨hs,hj⟩
  obtain ⟨hb,hi,hu⟩ := V.preceding_square hm (Real.exp (a*C)*(C/r))
  have hk : 0 ≤ K := by unfold K; positivity
  have hh (y) := (hx y).1
  choose h hd using fun y => (hx y).2
  exact ⟨WeightedHeight.variable_mean (V.E.normalized x) hf hh hi hk hu,
    SobolevLine.variable_mean (V.E.normalized x) ha hf hh h hd hb hi hk hu⟩

end
end Flows.Framework.YoungStructure.Realization
