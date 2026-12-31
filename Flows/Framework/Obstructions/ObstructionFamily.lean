module

public import Flows.Framework.Obstructions.ObstructionRegular

/-! # Analyticity of the perturbed renewal series -/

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

variable {U : Set ℂ} {u : Option ℕ → ℂ → ι → ℂ} {g : Option ℕ → ℂ → X → ℂ}

/-- Uniform domination on a parameter domain.
Choose the summable majorant for each future before
choosing either the index or the complex parameter. -/
structure Family (T : YoungStructure ψ X Y ι) (U : Set ℂ)
    (u : Option ℕ → ℂ → ι → ℂ) : Prop where
  domain : IsOpen U
  regular : ∀ i, Regular U fun n z => u n z i
  majorant : ∀ x, ∃ a : ι → ℝ, Summable a ∧
    ∀ i n z, z ∈ U → ‖u n z i‖ * T.q i x ≤ a i

namespace Family
variable {T}

/-- Analyticity under transfer.
Use a scalar series for each fixed terminal future. -/
theorem apply (h : Family T U u) (hg : ∀ x, Regular U fun n z => g n z x)
    (hL : 0 ≤ L) (hb : ∀ n z, z ∈ U → ∀ x, ‖g n z x‖ ≤ L) (x : X) :
    Regular U fun n z => transfer T (u n z) (g n z) x := by
  obtain ⟨a,ha,he⟩ := h.majorant x
  refine Regular.sum h.domain (ha.mul_right L)
    (fun i => (h.regular i).mul ((Regular.const U (T.q i x : ℂ)).mul
      (hg (T.B.inverse i x)))) ?_
  intro i n z hz
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (T.strips.positive _ _),← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hb _ _ hz _)
    (mul_nonneg (norm_nonneg _) (T.strips.positive i x).le)).trans
      (mul_le_mul_of_nonneg_right (he i n z hz) hL)

/-- Analyticity of every centered iterate. -/
theorem iterate (h : Family T U u) (ht : Long T) (hu : ∀ n z, z ∈ U → Close T (u n z))
    (hg : ∀ x, Regular U fun n z => g n z x)
    (hc : ∀ n z, z ∈ U → Control T (g n z) D) (hD : 0 ≤ D) (x₀ : X) (k : ℕ) (x : X) :
    Regular U fun n z => (centered T x₀ (u n z))^[k] (g n z) x := by
  induction k generalizing x with
  | zero => exact hg x
  | succ k ih =>
    have hf : 0 ≤ factor T := by linarith [(factor_range T).1]
    have he := h.apply ih (show 0 ≤ factor T^k*D by positivity)
      (fun n z hz => ((hc n z hz).iterate x₀ ht (hu n z hz) k).bound)
    simp only [iterate_succ_apply']
    exact (he x).sub (he x₀)

/-- Analyticity of the centered series.
The geometric majorant is common to all indices. -/
theorem series_regular (h : Family T U u) (ht : Long T) (hu : ∀ n z, z ∈ U → Close T (u n z))
    (hg : ∀ x, Regular U fun n z => g n z x)
    (hc : ∀ n z, z ∈ U → Control T (g n z) D) (hD : 0 ≤ D) (x₀ x : X) :
    Regular U fun n z => series T x₀ (u n z) (g n z) x :=
  Regular.sum h.domain ((summable_geometric_of_lt_one
    (by linarith [(factor_range T).1] : 0 ≤ factor T) (factor_range T).2).mul_right D)
    (fun k => h.iterate ht hu hg hc hD x₀ k x)
    (fun k n z hz => ((hc n z hz).iterate x₀ ht (hu n z hz) k).bound x)

/-- Analyticity of the discarded scalar. -/
theorem scalar_regular (h : Family T U u) (ht : Long T) (hu : ∀ n z, z ∈ U → Close T (u n z))
    (hg : ∀ x, Regular U fun n z => g n z x)
    (hc : ∀ n z, z ∈ U → Control T (g n z) D) (hD : 0 ≤ D) (x₀ : X) :
    Regular U fun n z => scalar T x₀ (u n z) (g n z) :=
  h.apply (h.series_regular ht hu hg hc hD x₀)
    (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (factor_range T).2.le)) hD)
    (fun n z hz => (hc n z hz).bound_series x₀ ht (hu n z hz)) x₀

end Family
end
end Flows.Framework.YoungStructure.Obstruction
