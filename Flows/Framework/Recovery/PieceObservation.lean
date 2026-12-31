module

public import Flows.Framework.Recovery.PieceData

/-! # Observation estimates for the grouped height pieces -/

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
variable {U : ℕ → (ℕ → ι) → ℝ → ℝ} {A B C c q : ℝ}

/-- Observation at an assigned label.
The integrated height size controls the absolute observation
with a loss linear in the scale plus the depth. -/
theorem piece_observation (h : PieceData V.E.m.snd U A B C c q)
    (t : ℝ) (hg : Measurable g) (hb : ∀ x, |g x| ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p : ℕ × ℕ,
      |V.pastObservation (localized B ⌈A*q⌉₊ U p) t g| ≤
        D*(q+(place ⌈A*q⌉₊ p).1)*pieceSize V.E.m.snd B ⌈A*q⌉₊ U p := by
  obtain ⟨K,hk,he⟩ := V.density_absolute
  let r := B*(A+1)+2
  have hr : 0 < r := by
    have := h.params.radius
    have := h.params.initial
    unfold r
    positivity
  refine ⟨(1+2*r)*K*|L|,by positivity,fun p => ?_⟩
  obtain ⟨hR,hm,hi,hf⟩ := h.section_bounds p
  refine (V.past_bound hm hR hf hi hk he t hg hb).2.2.trans ?_
  have hl : 1 ≤ q+(place ⌈A*q⌉₊ p).1 := h.scale.trans (le_add_of_nonneg_right (by positivity))
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => Real.sqrt_nonneg _)
  rw [mul_right_comm _ |L|,mul_right_comm (1+2*r) K]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_right _ hk.le
  unfold r
  linarith

/-- Zero height factor.
An empty label has zero observation at all times. -/
theorem recovered_zero (y : ℕ → ι) (t : ℝ) (g : M → ℝ) :
    (V.recovered y 0).observe ψ T.u T.ν t g = 0 := by
  have hf : HeightFactor 0 := ⟨measurable_const,MemLp.zero,1,le_rfl,fun _ _ => rfl⟩
  rw [V.recovered_observe y hf]
  simp [atPast]

/-- Integration of grouped profiles.
At every occupied label use the product formula almost
everywhere. At an unused label both integrals vanish. -/
theorem grouped_observation (h : PieceData V.E.m.snd U A B C c q)
    (t : ℝ) (hg : Measurable g) (hb : ∀ x, |g x| ≤ L) (k e : ℕ) :
    let G := fun y => (V.recovered y (groupedHeight A B q U k e y)).observe ψ T.u T.ν t g
    Integrable G V.E.m.snd ∧ (∫ y, G y ∂V.E.m.snd) =
      grouped ⌈A*q⌉₊ 0 (fun p => V.pastObservation (localized B ⌈A*q⌉₊ U p) t g) k e := by
  obtain ⟨K,hk,he⟩ := V.density_absolute
  dsimp only [groupedHeight]
  by_cases ha : (k,e) ∈ range (place ⌈A*q⌉₊)
  · obtain ⟨p,hp⟩ := ha
    obtain ⟨hR,hm,hi,hf⟩ := h.section_bounds p
    have heq := assigned ⌈A*q⌉₊ 0 (localized B ⌈A*q⌉₊ U) p
    have heq' := assigned ⌈A*q⌉₊ 0 (fun p => V.pastObservation (localized B ⌈A*q⌉₊ U p) t g) p
    rw [hp] at heq heq'
    simp only [heq,heq']
    obtain ⟨hint,heq'',_⟩ := V.past_bound hm hR hf hi hk he t hg hb
    exact ⟨hint,heq''⟩
  simp [unused _ _ ha,V.recovered_zero]

end
end Flows.Framework.YoungStructure.Realization
