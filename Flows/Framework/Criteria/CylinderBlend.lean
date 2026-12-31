module

public import Flows.Framework.Criteria.CylinderDescendants
public import Flows.Framework.Criteria.CylinderAtom

/-! # Averaging pair measures over retained cylinders -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}

namespace Cylinders
variable {r lam : ℝ} {width : List ι → ℝ}

variable {x : X} {p : ℕ → List ι} {κ t : ℝ}
variable {d : X → X → ℝ} {C c η K : ℝ} {m : Measure Y}
variable {E L : ℝ}
open scoped Classical
variable {w : List ι} {τ : List ι → Measure (Triple X)}

/-- Normalized combination.
Scale each measure by its share of the retained mass. -/
def blend {I Z : Type*} [MeasurableSpace Z] (a : I → ℝ≥0∞) (μ : I → Measure Z) :=
  (∑' i, a i)⁻¹ • Measure.sum (fun i => a i • μ i)

section
variable {I Z W : Type*} [Countable I] [MeasurableSpace Z] [MeasurableSpace W]
    {a : I → ℝ≥0∞} {μ : I → Measure Z}

/-- Evaluation on arbitrary sets.
Countability allows evaluation even before choosing
a measurable representative of a test set. -/
theorem blend_apply (a : I → ℝ≥0∞) (μ : I → Measure Z) (A : Set Z) :
    blend a μ A = (∑' i, a i)⁻¹ * ∑' i, a i * μ i A := by
  simp only [blend,smul_apply,Measure.sum_apply_of_countable,smul_eq_mul]

/-- Mass of the combination.
Only the measures with nonzero coefficients enter. -/
theorem blend_mass (hp : (∑' i, a i) ≠ 0) (hf : (∑' i, a i) ≠ ⊤)
    (h : ∀ i, a i ≠ 0 → μ i univ = 1) : blend a μ univ = 1 := by
  rw [blend_apply]
  refine Eq.trans (congrArg ((∑' i, a i)⁻¹ * ·) (tsum_congr (g := a) ?_))
    (ENNReal.inv_mul_cancel hp hf)
  intro i
  by_cases he : a i = 0
  · simp [he]
  rw [h i he,mul_one]

/-- Common full sets.
A property holding almost everywhere for every contributing
measure holds almost everywhere for their combination. -/
theorem blend_ae {P : Z → Prop} (h : ∀ i, a i ≠ 0 → ∀ᵐ z ∂μ i, P z) :
    ∀ᵐ z ∂blend a μ, P z := by
  rw [ae_iff,blend_apply]
  suffices (∑' i, a i * μ i {z | ¬P z}) = 0 by rw [this,mul_zero]
  rw [tsum_eq_zero_iff]
  intro i
  by_cases he : a i = 0
  · simp [he]
  rw [ae_iff.mp (h i he),mul_zero]

omit [Countable I] in
/-- Lower estimate with a product measure.
Integrate the section measure against each term before summing. -/
theorem blend_lower {ν : Measure W} [SFinite ν] {U : Set (Z × W)}
    (hu : MeasurableSet U) {b : ℝ≥0∞} (hp : (∑' i, a i) ≠ 0) (hf : (∑' i, a i) ≠ ⊤)
    (h : ∀ i, a i ≠ 0 → b ≤ ((μ i).prod ν) U) :
    b ≤ ((blend a μ).prod ν) U := by
  rw [Measure.prod_apply hu,blend,lintegral_smul_measure,lintegral_sum_measure,smul_eq_mul]
  calc
    b = (∑' i, a i)⁻¹ * ∑' i, a i * b := by
      rw [ENNReal.tsum_mul_right,← mul_assoc,ENNReal.inv_mul_cancel hp hf,one_mul]
    _ ≤ _ := by
      apply mul_le_mul_right
      apply tsum_le_tsum
      intro i
      dsimp only
      rw [lintegral_smul_measure,smul_eq_mul]
      by_cases he : a i = 0
      · simp [he]
      exact mul_le_mul_right ((h i he).trans_eq (Measure.prod_apply hu)) _
end

/-- Marginal estimate after normalization.
Summing the endpoint estimate over the retained descendants
costs a geometric factor. Normalization costs at most two. -/
theorem blend_endpoint (hs : Sizes width lam) (hr : 0 < r) (hk : 0 < κ)
    (he : 0 ≤ E) (hK : 0 ≤ K)
    (hex : ∀ v, T.ν (exitSet T width r v) ≤ ENNReal.ofReal E *
      ENNReal.ofReal ((r/width v)^κ) * T.ν (wordStrip T.F T.A v))
    (hm : T.ν (wordStrip T.F T.A w) ≤ 2 * ∑' v, retained T width r L w v)
    (hp : (∑' v, retained T width r L w v) ≠ 0)
    (hf : (∑' v, retained T width r L w v) ≠ ⊤)
    (A : Set X) (U : Set (Triple X))
    (hτ : ∀ v, Eligible T width r w v ∧ width v ≤ L*r →
      T.ν (wordStrip T.F T.A v) * τ v U ≤ ENNReal.ofReal K * T.ν (A ∩ wordStrip T.F T.A v)) :
    T.ν (wordStrip T.F T.A w) * blend (retained T width r L w) τ U ≤
      ENNReal.ofReal (2*(E*K*(1-lam^κ)⁻¹)) * T.ν (A ∩ wordStrip T.F T.A w) := by
  let _ := T.countable
  let P := fun v => Eligible T width r w v ∧ width v ≤ L*r
  have hu := descendant_sum T hs hr one_pos hk w A P
    (fun _ h => ⟨h.1.1,by rw [one_mul]; exact h.1.2⟩)
  rw [blend_apply,← mul_assoc]
  refine (mul_le_mul_left (mul_le_mul_left hm _) _).trans ?_
  rw [mul_assoc 2,ENNReal.mul_inv_cancel hp hf,mul_one]
  simp only [Real.one_rpow,mul_one] at hu
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul (mul_nonneg he hK),ENNReal.ofReal_mul he,mul_assoc 2,
    mul_assoc (ENNReal.ofReal E * ENNReal.ofReal K)]
  apply mul_le_mul_right
  refine le_trans ?_ (mul_le_mul_right hu _)
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro v
  dsimp only
  by_cases hv : P v
  · have ht := hτ v hv
    rw [retained,ite_eq_left hv,ite_eq_left hv]
    refine (mul_le_mul_left (hex v) _).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_right ht _).trans_eq (by ring)
  rw [retained,ite_eq_right hv,zero_mul]
  exact zero_le

end Cylinders
end
end Flows.Framework
