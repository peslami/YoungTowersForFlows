module

public import Flows.Anosov.Pressure.PlaquePacking

/-! # Bounding the contribution of each element of a terminal cover -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

/-- Tail of a separated sum.
Translate to time s and apply the upper estimate on the image arc.
The initial segment of each weight differs from the center weight by
at most the uniform terminal distortion factor. -/
theorem tail_at (h : ∀ E ∈ C, ∀ p : ℝ, ∀ F : Finset ℝ,
    (∀ x ∈ F, dist p x ≤ r) → E.SeparatedAt (t-s) ρ F →
    ∑ x ∈ F, E.weight φ P (t-s) x ≤ B) (hc : Translated C)
    (ha : 0 < a) (hf : HolderControl φ α K) (hα : 0 < α) (hD : D ∈ C)
    (p : ℝ) (hs : 0 ≤ s) (_ht : s ≤ t) {F : Finset ℝ} (hF : D.SeparatedAt t ρ F)
    (hb : ∀ x ∈ F, D.d s p x < r) :
    ∑ x ∈ F, D.weight φ P t x ≤
      exp (K / (a*α) * r^α) * B * D.weight φ P s p := by
  obtain ⟨E,hE,e,he,hd,hd'⟩ := hc.coordinates hD s
  have h₁ : ∀ y ∈ F.image e, dist (e p) y ≤ r := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [← hd']
    exact (hb x hx).le
  have h₂ : E.SeparatedAt (t-s) ρ (F.image e) := by
    intro u hu v hv huv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    rw [hd,sub_add_cancel]
    exact hF x hx y hy (fun hxy => huv (congrArg e hxy))
  have hm := h E hE (e p) _ h₁ h₂
  rw [Finset.sum_image e.injective.injOn] at hm
  let R := exp (K / (a*α) * r^α)
  calc
    _ ≤ ∑ x ∈ F, R * D.weight φ P s p * E.weight φ P (t-s) (e x) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [weight_split (hf.continuous hα) he P t x]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      have hh := (abs_le.mp (D.cost_distortion (P := P) hf hα ha hs (hb x hx).le)).1
      unfold R weight
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
      rw [← Finset.mul_sum,mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (exp_pos _).le) (exp_pos _).le

/-- Uniform tail bound. -/
theorem PackingUpper.tail (h : PackingUpper C φ P r ρ B) (hc : Translated C)
    (ha : 0 < a) (hf : HolderControl φ α K) (hα : 0 < α) (hD : D ∈ C)
    (p : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) {F : Finset ℝ} (hF : D.SeparatedAt t ρ F)
    (hb : ∀ x ∈ F, D.d s p x < r) :
    ∑ x ∈ F, D.weight φ P t x ≤
      exp (K / (a*α) * r^α) * B * D.weight φ P s p :=
  tail_at (fun E hE q => h E hE q _ (sub_nonneg.mpr ht)) hc ha hf hα hD p hs ht hF hb

end Flows.Anosov.Flow.LeafDistance
