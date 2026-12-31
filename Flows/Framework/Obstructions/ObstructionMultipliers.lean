module

public import Flows.Framework.Obstructions.ObstructionExponential
public import Flows.Framework.Obstructions.ObstructionCircle

/-! # Return frequencies and analytic transfer families -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Past Tower
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)
    {a : ℝ} {b : Option ℕ → ℝ} {d : ι → ℝ}

/-- Translated parameter.
The index none will correspond to zero frequency. -/
def parameter (b : Option ℕ → ℝ) (n : Option ℕ) (z : ℂ) := ↑(b n)*Complex.I+z

/-- Strip multiplier.
The oscillation coming from the change of origins has
already been removed. -/
def wave (d : ι → ℝ) (b : Option ℕ → ℝ) (n : Option ℕ) (z : ℂ) (i : ι) :=
  Complex.exp (-parameter b n z * d i)

/-- Return of the phases.
All symbols use the same diverging sequence of frequencies. -/
structure Returns (d : ι → ℝ) (b : Option ℕ → ℝ) : Prop where
  zero : b none = 0
  diverges : Tendsto (fun n => b (some n)) atTop atTop
  limit : ∀ i, Tendsto (fun n => Complex.exp (-(b (some n) : ℂ) * Complex.I * d i))
    atTop (𝓝 1)

omit [MeasurableSpace ι] in
/-- Existence of a sequence.
Include the unshifted disk as the limiting member. -/
theorem returning [Countable ι] (d : ι → ℝ) : ∃ b, Returns d b := by
  obtain ⟨c,hc,he⟩ := return_frequencies d
  exact ⟨fun n => n.elim 0 c,rfl,hc,he⟩

omit [MeasurableSpace ι] in
/-- Modulus on the translated disk. -/
theorem wave_norm (d : ι → ℝ) (b : Option ℕ → ℝ) (n : Option ℕ) (z : ℂ) (i : ι) :
    ‖wave d b n z i‖ = Real.exp (-z.re*d i) := by
  simp [wave,parameter,Complex.norm_exp,Complex.mul_re]

omit [MeasurableSpace ι] in
/-- Analyticity of each multiplier. -/
theorem Returns.regular (h : Returns d b) (U : Set ℂ) (i : ι) :
    Regular U (fun n z => wave d b n z i) := by
  refine ⟨fun n => by unfold wave parameter; fun_prop,fun z _ => ?_⟩
  have hm : Continuous (fun w : ℂ => Complex.exp (-w*d i)) := by fun_prop
  have he := ((h.limit i).comp (tendsto_fst (g := 𝓝 z))).mul
    ((hm.tendsto z).comp tendsto_snd)
  simp only [comp_def,one_mul,← Complex.exp_add] at he
  simp only [wave,parameter,h.zero,Complex.ofReal_zero,zero_mul,zero_add,neg_add,
    add_mul,neg_mul]
  simpa only [neg_mul] using he

/-- Summable majorants on the disk. -/
theorem Returns.family (h : Returns d b) (hd : ∀ i, 0 ≤ d i)
    (he : ∀ x, Summable fun i => T.q i x * Real.exp (a*d i))
    {U : Set ℂ} (ho : IsOpen U) (ha : ∀ z ∈ U, ‖z‖ ≤ a) : Family T U (wave d b) := by
  refine ⟨ho,h.regular U,fun x => ⟨_,he x,?_⟩⟩
  intro i n z hz
  rw [wave_norm,mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((neg_le_abs _).trans ((Complex.abs_re_le_norm z).trans (ha z hz))) (hd _)))
    (T.strips.positive _ _).le

/-- Strict bound to the right.
The rate is independent of the translation index. -/
theorem right (hd : ∀ i, T.c ≤ d i) (b : Option ℕ → ℝ) (n : Option ℕ)
    {z : ℂ} (hz : 0 < z.re) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ Size T (wave d b n z) r := by
  refine ⟨Real.exp (-z.re*T.c),(Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hz) T.positive),
    size_of_norm T (fun i => ?_)⟩
  rw [wave_norm]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hd i) (neg_nonpos.mpr hz.le))

end
end Flows.Framework.YoungStructure.Obstruction
