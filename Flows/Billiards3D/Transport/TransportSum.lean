import Flows.Billiards3D.Transport.TransportStep

/-! # Uniform comparison after summing all retained impacts -/

open Billiard3D MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

namespace Transport
variable {U : Type} [MeasurableSpace U] {μ : Measure U}
  {r q θ A B C : ℝ} {χ : ℕ → U → ℝ} {d z : ℕ → U → ℝ → ℝ}




/-- Telescoping with two geometric rates. -/
theorem telescope {f : ℕ → ℝ} (hq : q ∈ Ico (0:ℝ) 1) (ht : θ ∈ Ico (0:ℝ) 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : ∀ k, |f k| ≤ |f (k+1)| + A*q^k + B*θ^k)
    (hn : ∃ n, f n = 0) :
    |f 0| ≤ A*(1-q)⁻¹ + B*(1-θ)⁻¹ := by
  have h (n : ℕ) : |f 0| ≤ |f n| + A * ∑ k ∈ Finset.range n, q^k +
      B * ∑ k ∈ Finset.range n, θ^k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      linarith only [hs n,ih]
  obtain ⟨n,hn⟩ := hn
  have H := h n
  rw [hn,abs_zero,zero_add] at H
  exact H.trans (add_le_add (mul_le_mul_of_nonneg_left (geometric hq n) ha)
    (mul_le_mul_of_nonneg_left (geometric ht n) hb))

/-- Observation sum, independent of the last collision.
The local term is the only place requiring a bound on the
variation of the observation along a single regular flight. -/
theorem Evolution.compare [IsFiniteMeasure μ] (H : Evolution μ χ d z r q θ A B C)
    (hd : ∀ n, Integrable (Function.uncurry (d n)) (μ.prod volume))
    (hz : ∀ n, Integrable (Function.uncurry (z n)) (μ.prod volume))
    (hc : ∀ n, Measurable (χ n)) (g : ℕ → U → ℝ → ℝ)
    (gm : ∀ n, Measurable (Function.uncurry (g n))) (hg : ∀ n u s, |g n u s| ≤ 1)
    {L : ℝ} (hl : 0 ≤ L)
    (hs : ∀ n, |localTerm μ (χ n) (d n) (g n) (g (n+1))| ≤ L*r*q^n)
    (hn : ∃ n, read μ (d n) (g n) = 0) :
    |read μ (d 0) (g 0)| ≤
      ((L+μ.real univ*B)*(1-q)⁻¹+(A+B*r*(1-q)⁻¹)*C*(1-θ)⁻¹)*r := by
  obtain ⟨hA,hB,hC⟩ := H.constants
  have hr := H.scale
  have hq := sub_pos.mpr H.ratio.2
  let D := (L+μ.real univ*B)*r
  let E := (A+B*r*(1-q)⁻¹)*C*r
  have hd' : 0 ≤ D := by unfold D; positivity
  have he' : 0 ≤ E := by unfold E; positivity
  refine (telescope (f := fun k => read μ (d k) (g k)) H.ratio H.cutoff hd' he' ?_ hn).trans
    (le_of_eq (by unfold D E; ring))
  intro k
  rw [H.observe k hd (hz k) (hc k) _ _ (gm k) (gm (k+1)) (hg k) (hg (k+1))]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (hs k) le_rfl)) (H.correction k _ (hg (k+1)))))
      (H.omission k _ (hg k))).trans ?_)
  exact le_of_eq (by unfold D E read; ring)

end Transport
end Flows.Billiards3D.Front.Rotation
