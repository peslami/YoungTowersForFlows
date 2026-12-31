module

public import Flows.Framework.Cancellation.ReplacementSum

/-! # Splitting the initial factor at the large-factor cutoff -/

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

/-- Initial split.
Keep the original variables on the upper tail and push
the retained part forward to the space of pairs. -/
theorem gap_cut (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (he : 0 ≤ η) (he' : η ≤ 1) (ht : 0 < t) (n i k : ℕ)
    (hp : Measurable p) (hm : Measurable Λ) (R : ℝ) :
    let F := pairGap (V.transported (V.entryDifference B v n i η t) k)
    productHeight π₀ (F ∘ p) ≤
      productHeight (π₀.restrict {z | R < Λ z}) (F ∘ p) +
        productHeight ((π₀.restrict {z | Λ z ≤ R}).map p) F := by
  intro F
  let S := {z | R < Λ z}
  let U := {z | Λ z ≤ R}
  have hs : MeasurableSet S := measurableSet_lt measurable_const hm
  have hx : π₀.restrict S + π₀.restrict U = π₀ := by
    rw [show U = Sᶜ by ext z; simp [S,U],Measure.restrict_add_restrict_compl hs]
  obtain ⟨hf,hb⟩ := V.transported_gap h hv hc ha he he' ht n i k hp
  obtain ⟨hf',hb'⟩ := V.transported_gap h hv hc ha he he' ht n i k measurable_id
  have hi := (HeightBound.product (m := π₀.restrict S) hf hb (by positivity)).1
  have hj := (HeightBound.product (m := (π₀.restrict U).map p) (F := F) hf' hb'
    (by positivity)).1
  have h₁ : 0 ≤ productHeight (π₀.restrict S) (F ∘ p) := Real.sqrt_nonneg _
  have h₂ : 0 ≤ productHeight ((π₀.restrict U).map p) F := Real.sqrt_nonneg _
  refine (heightMass_bound (m := π₀) (F := F ∘ p) hf (add_nonneg h₁ h₂) ?_).2
  have hw : Measurable (fun z => heightMass (F z)) := measurable_heightMass (F := F) hf'
  refine le_trans (b := ENNReal.ofReal (productHeight (π₀.restrict S) (F ∘ p)^2 +
    productHeight ((π₀.restrict U).map p) F ^ 2)) ?_ (ENNReal.ofReal_le_ofReal ?_)
  · rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← heightMass_integral (F := F ∘ p) hf hi,← heightMass_integral (F := F) hf' hj,
      lintegral_map hw hp]
    change _ ≤ (∫⁻ z, heightMass (F (p z)) ∂π₀.restrict S) +
      ∫⁻ z, heightMass (F (p z)) ∂π₀.restrict U
    rw [← lintegral_add_measure,hx]
    exact le_rfl
  rw [add_sq]
  nlinarith [mul_nonneg h₁ h₂]

/-- Common power saving.
Use a single exponent for the large factors, separations
and terminal gap, with no dependence on the block length. -/
theorem gap_power {P Q J : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J)
    (he : 0 ≤ η) (hr : 0 < r) (hr' : r ≤ 1) :
    P*r^(-η+β*γ₁/2) + (Q*r^2 + J*r^(-η+α/4)) ≤
      (P+Q+J)*r^(-η+min 1 (min (β*γ₁/2) (α/4))) := by
  let δ := min 1 (min (β*γ₁/2) (α/4))
  have h₁ : δ ≤ β*γ₁/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : δ ≤ α/4 := (min_le_right _ _).trans (min_le_right _ _)
  have h₃ : δ ≤ 1 := min_le_left _ _
  rw [add_mul,add_mul,add_assoc,show r^2 = r^(2:ℝ) by norm_num]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hr hr' (add_le_add le_rfl h₁)) hp)
    (add_le_add (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr hr' (show -η+δ ≤ 2 by linarith)) hq)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr'
        (add_le_add le_rfl h₂)) hj))

end
end Flows.Framework.YoungStructure.Realization
