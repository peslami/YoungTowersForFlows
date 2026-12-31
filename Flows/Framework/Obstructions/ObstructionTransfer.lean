module

public import Flows.Framework.Obstructions.ObstructionVariation
public import Flows.Framework.Criteria.WordComparison

/-! # Complex multipliers on the branches -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Past Tower
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)
    {f : X → ℂ} {D L H : ℝ}

variable {u : ι → ℂ} {ε : ℝ}

/-- Transfer with complex coefficients.
The multiplier is constant on the departure strip. -/
def transfer (u : ι → ℂ) (f : X → ℂ) (x : X) :=
  ∑' i, u i * ((T.q i x : ℂ)*f (T.B.inverse i x))

/-- Weighted size.
The bound is uniform in the terminal future. -/
def Size (u : ι → ℂ) (ε : ℝ) : Prop :=
  ∀ x, ∃ t ≤ ε, HasSum (fun i => ‖u i‖ * T.q i x) t

variable {T}

/-- Transfer series.
The norm of every partial contribution is bounded by
the corresponding weighted coefficient times the supremum. -/
theorem Size.bound (h : Size T u ε) (hf : ∀ x, ‖f x‖ ≤ L) (x : X) :
    Summable (fun i => u i * ((T.q i x : ℂ)*f (T.B.inverse i x))) ∧
    ‖transfer T u f x‖ ≤ ε*L := by
  obtain ⟨t,ht,hs⟩ := h x
  have he (i : ι) : ‖u i * ((T.q i x : ℂ)*f (T.B.inverse i x))‖ ≤ ‖u i‖*T.q i x*L := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (T.strips.positive _ _),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf _) (mul_nonneg (norm_nonneg _) (T.strips.positive _ _).le)
  have hm := hs.mul_right L
  have hh := Summable.of_norm_bounded hm.summable he
  exact ⟨hh,(norm_tsum_le_tsum_norm hh.norm).trans
    ((hh.norm.tsum_le_tsum he hm.summable).trans
      (hm.tsum_eq.le.trans (mul_le_mul_of_nonneg_right ht ((norm_nonneg _).trans (hf x)))))⟩

/-- Hölder estimate with multipliers.
Sum against the two weight families at the endpoints. -/
theorem Size.variation (h : Size T u ε) (hf : ∀ x, ‖f x‖ ≤ L)
    (hh : ∀ x z, ‖f x - f z‖ ≤ H * dist x z ^ T.ζ)
    (hH : 0 ≤ H) (x z : X) :
    ‖transfer T u f x - transfer T u f z‖ ≤
      (ε+ε) * (T.C*L + H*T.lam^T.ζ) * dist x z ^ T.ζ := by
  obtain ⟨s,hs,ha⟩ := h x
  obtain ⟨t,ht,hb⟩ := h z
  have hm := (ha.add hb).mul_right ((T.C*L + H*T.lam^T.ζ) * dist x z ^ T.ζ)
  have hu := ((h.bound hf x).1.sub (h.bound hf z).1).norm
  unfold transfer
  rw [← (h.bound hf x).1.tsum_sub (h.bound hf z).1]
  refine (norm_tsum_le_tsum_norm hu).trans ((hu.tsum_le_tsum ?_ hm.summable).trans
    (hm.tsum_eq.le.trans ?_))
  · intro i
    rw [← mul_sub,norm_mul,← mul_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (branch T hf hh hH i x z) (norm_nonneg _)
  have hL := (norm_nonneg _).trans (hf x)
  have hc := T.constant
  have hl := T.distortion.factor.le
  rw [mul_assoc (ε+ε)]
  exact mul_le_mul_of_nonneg_right (add_le_add hs ht) (by positivity)

/-- Unit multiplier plus an error.
Separate the untwisted transfer before estimating oscillation. -/
theorem Size.split (h : Size T (fun i => u i - 1) ε) (hf : ∀ x, ‖f x‖ ≤ L) (x : X) :
    transfer T u f x = applyZero T f x + transfer T (fun i => u i - 1) f x := by
  have hs := (average (fun i => (T.strips.positive i x).le)
    (weights T x) (f := fun i => f (T.B.inverse i x)) (fun _ => hf _)).1
  unfold transfer applyZero
  rw [← hs.tsum_add (h.bound hf x).1]
  apply tsum_congr
  intro i
  ring

end
end Flows.Framework.YoungStructure.Obstruction
