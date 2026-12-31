module

public import Flows.Framework.Mixing.HeightKernel

/-! # Thickening a Hölder density on one unstable plaque -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}
universe v
variable [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {T : YoungStructure ψ X Y ι} {σ : SignedMeasure M} {C A a c δ : ℝ}
variable {μ : Measure M} {P d q t : ℝ} {g : M → ℝ}
namespace Thickening
variable {ξ γ N : ℝ} {k : ℝ → ℝ} {F : X → ℝ}

/-- Product profile. The future density
and the height kernel are multiplied on a fixed plaque. -/
noncomputable def Kernel.profile (h : Kernel k δ ξ K) (hs : δ ≤ 1) (hk : 0 < K)
    (y : Y) (hm : Measurable F) (hn : 0 < N) (hf : ∀ x, |F x| ≤ N) : Profile X Y where
  past := y
  value x s := F x * k s
  measurable := (hm.comp measurable_fst).mul (h.measurable.comp measurable_snd)
  bounded := ⟨2,N*K,by norm_num,by positivity,fun x s he => by
    rw [h.support s (by linarith),mul_zero],fun x =>
      h.height.scale (mul_le_mul_of_nonneg_right (hf x) hk.le)⟩

omit [MeasurableSpace Y] [MetricSpace Y] in
/-- Profile regularity. The diameter of the
future space is at most one, so the exponent can be reduced
from γ to ξ. -/
theorem Kernel.regular (h : Kernel k δ ξ K) (hs : δ ≤ 1) (hk : 0 < K)
    (y : Y) (hm : Measurable F) (hn : 0 < N) (hf : ∀ x, |F x| ≤ N)
    (hd : ∀ x z : X, dist x z ≤ 1) (hx : 0 < ξ) (hx' : ξ ≤ 1)
    (hγ : ξ ≤ γ) (hu : ∀ x z, |F x - F z| ≤ N * dist x z ^ γ) :
    (h.profile hs hk y hm hn hf).Regular (N*K) ξ 2 where
  constant := by positivity
  exponent := ⟨hx,hx'⟩
  radius := by norm_num
  support x s he := by
    change F x * k s = 0
    rw [h.support s (by linarith),mul_zero]
  height x := h.height.scale (mul_le_mul_of_nonneg_right (hf x) hk.le)
  translate x v hv := by
    simp only [profile,← mul_sub]
    apply (h.translate v hv).scale
    rw [← mul_assoc]
    gcongr
    exact hf _
  future x z := by
    simp only [profile,← sub_mul]
    apply h.height.scale
    rw [mul_right_comm N]
    apply mul_le_mul_of_nonneg_right _ hk.le
    refine (hu x z).trans (mul_le_mul_of_nonneg_left ?_ hn.le)
    by_cases he : x = z
    · simp [he,Real.zero_rpow hx.ne',Real.zero_rpow (hx.trans_le hγ).ne']
    exact Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr he) (hd x z) hγ

omit [MeasurableSpace Y] [MetricSpace Y] [MetricSpace X] in
/-- Mass of the product profile. Normalization
of the height integral leaves the original future integral. -/
theorem Kernel.profile_mass (h : Kernel k δ ξ K) (hs : δ ≤ 1) (hk : 0 < K)
    (y : Y) (hm : Measurable F) (hn : 0 < N) (hf : ∀ x, |F x| ≤ N) (ν : Measure X) :
    (h.profile hs hk y hm hn hf).mass ν = ∫ x, F x ∂ν := by
  simp [Profile.mass,profile,integral_const_mul,h.mass]

end Thickening
end Flows.Framework
