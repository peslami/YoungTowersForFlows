module

public import Flows.Framework.Plaques.ScaleInterpolation

/-! # Amplitudes from regular profiles at each scale -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
variable [MetricSpace X]

/-- Normalization. Assign one half of the
amplitude bound to each of the two estimates. -/
theorem Profile.normalize_amplitude (hk : 0 < K)
    (hs : ∀ x s, R ≤ |s| → u.value x s = 0)
    (hu : ∀ x, HeightBound (u.value x) K)
    (hf : ∀ x z, HeightBound (fun s => u.value x s - u.value z s) (K * dist x z ^ γ)) :
    (u.scale (2*K)⁻¹).Amplitude γ R := by
  have he : |(2*K)⁻¹| * K = 1/2 := by
    rw [abs_of_pos (by positivity)]
    field_simp
  refine ⟨fun x s h => by simp [scale,hs x s h],1/2,1/2,by norm_num,by norm_num,
    by norm_num,fun x => (hu x).scale he.le,fun x z => ?_⟩
  simp only [scale,← mul_sub]
  exact (hf x z).scale (by rw [← mul_assoc,he])

/-- Amplitude of a dyadic input.
Each input equals the stated scalar times an amplitude on the
original plaque. The scalar is independent of the smoothing parameter. -/
theorem Profile.Regular.scale_amplitude (h : u.Regular K α R)
    (hd : ∀ x z : X, dist x z ≤ 1) (hq : 0 ≤ Q) (i : ℕ) :
    ∃ w : Profile X Y, w.past = u.past ∧ w.Amplitude (α/2) (R+1) ∧
      u.scaleInput Q i = w.scale (2*K*((2:ℝ)⁻¹ ^ i) ^ (α/2)) := by
  let D := K*((2:ℝ)⁻¹ ^ i) ^ (α/2)
  have hk := h.constant
  have hp : 0 < D := by unfold D; positivity
  obtain ⟨hs,hu,hf⟩ := h.scale_bounds hd hq i
  refine ⟨_,?_,Profile.normalize_amplitude hp hs hu hf,?_⟩
  · by_cases he : i = 0 <;> simp [Profile.scale,scaleInput,he,quarter]
  rw [mul_assoc]
  change u.scaleInput Q i = ((u.scaleInput Q i).scale (2*D)⁻¹).scale (2*D)
  have hn : 2*D ≠ 0 := by positivity
  generalize u.scaleInput Q i = p
  cases p
  simp only [Profile.scale,Profile.mk.injEq,true_and]
  funext x s
  rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]

/-- Summable weights.
The growth allowed in the centered estimate is smaller than
the decay of the amplitude coefficient. -/
theorem scale_summable (ha : 0 < α) {ξ : ℝ} (hx : ξ ≤ α/4) :
    Summable (fun i : ℕ => ((2:ℝ)⁻¹ ^ i) ^ (α/2) * 2 ^ (ξ*i)) := by
  have he (i : ℕ) :
      ((2:ℝ)⁻¹ ^ i) ^ (α/2) * 2 ^ (ξ*i) = ((2:ℝ) ^ (ξ-α/2)) ^ i := by
    rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_natCast_mul (by norm_num),
      Real.inv_rpow (by norm_num),← Real.rpow_neg (by norm_num),← Real.rpow_add (by norm_num)]
    ring_nf
  simp_rw [he]
  exact summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

end
end Flows.Framework
