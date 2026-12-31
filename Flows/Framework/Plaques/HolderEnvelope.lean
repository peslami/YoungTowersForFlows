module

public import ErgodicTheory.Observables.Bounds
public import Flows.Framework.Mixing.SinglePlaque

/-! # Lipschitz approximation of bounded Hölder functions -/

@[expose] public section
open MeasureTheory Set Filter Function Topology
namespace Flows.Framework
variable {M E : Type*} [MetricSpace M] [NormedAddCommGroup E]
    {α β δ K L P d t : ℝ}

/-- Continuity. Any positive exponent gives
continuity on the whole metric space. -/
theorem HolderControl.continuous {f : M → E} (h : HolderControl f α K) (ha : 0 < α) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  have ht : ContinuousAt (fun y => K * dist y x ^ α) x :=
    continuousAt_const.mul ((continuousAt_id.dist continuousAt_const).rpow_const (.inr ha.le))
  have he : Tendsto (fun y => K * dist y x ^ α) (𝓝 x) (𝓝 0) := by
    simpa [ContinuousAt,Real.zero_rpow ha.ne'] using ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => dist_nonneg) (fun y => by rw [dist_eq_norm]; exact h.variation y x)

/-- Lower Lipschitz envelope. The slope is
chosen according to the desired approximation scale. -/
noncomputable def envelope (g : M → ℝ) (L : ℝ) (x : M) :=
  ⨅ y : M, g y + L * dist x y

variable {g : M → ℝ}

/-- Envelope bounds. Each point supplies a
competitor. The original lower bound remains valid. -/
theorem HolderControl.envelope_bounds (h : HolderControl g β K) (hl : 0 ≤ L) (x : M) :
    -K ≤ envelope g L x ∧ ∀ y, envelope g L x ≤ g y + L * dist x y := by
  let _ : Nonempty M := ⟨x⟩
  have he (y : M) : -K ≤ g y + L * dist x y :=
    le_add_of_le_of_nonneg (abs_le.mp (by simpa using h.bound y)).1 (by positivity)
  exact ⟨le_ciInf he,fun y => ciInf_le ⟨-K,by rintro _ ⟨z,rfl⟩; exact he z⟩ y⟩

/-- Lipschitz bound. The triangle inequality
transfers a competitor from one point to another. -/
theorem HolderControl.envelope_lip (h : HolderControl g β K) (hl : K ≤ L) :
    HolderControl (envelope g L) 1 L := by
  have hp := h.nonneg.trans hl
  have aux (x z : M) : envelope g L x ≤ envelope g L z + L * dist x z := by
    let _ : Nonempty M := ⟨x⟩
    apply le_ciInf_add
    intro y
    exact (h.envelope_bounds hp x).2 y |>.trans (by
      linarith only [mul_le_mul_of_nonneg_left (dist_triangle x z y) hp])
  refine ⟨hp,fun x => ?_,fun x z => ?_⟩
  · rw [Real.norm_eq_abs,abs_le]
    obtain ⟨ha,hb⟩ := h.envelope_bounds hp x
    have hx : g x ≤ K := (le_abs_self _).trans (by simpa using h.bound x)
    exact ⟨(neg_le_neg hl).trans ha,by simpa using (hb x).trans (by simpa using hx.trans hl)⟩
  · rw [Real.norm_eq_abs,Real.rpow_one,abs_le]
    have he := aux z x
    rw [dist_comm z x] at he
    constructor <;> linarith only [he,aux x z]

/-- Approximation at scale δ. For competitors
farther than δ the linear penalty dominates the Hölder error.
For closer competitors the error is already small. -/
theorem HolderControl.approximate (h : HolderControl g β K)
    (hb : 0 < β) (hb' : β ≤ 1) (hd : 0 < δ) (hs : δ ≤ 1) :
    let L := K * δ ^ (β-1)
    HolderControl (envelope g L) 1 L ∧ ∀ x, |g x - envelope g L x| ≤ K * δ ^ β := by
  intro L
  have hk := h.nonneg
  have hl : K ≤ L := le_mul_of_one_le_right hk
    (by simpa using Real.rpow_le_rpow_of_nonpos hd hs (sub_nonpos.mpr hb'))
  have hp := hk.trans hl
  refine ⟨h.envelope_lip hl,fun x => ?_⟩
  let _ : Nonempty M := ⟨x⟩
  have hu : envelope g L x ≤ g x := by simpa using (h.envelope_bounds hp x).2 x
  rw [abs_of_nonneg (sub_nonneg.mpr hu),sub_le_comm]
  apply le_ciInf
  intro y
  have hv := (le_abs_self _).trans (show |g x - g y| ≤ K * dist x y ^ β by
    simpa using h.variation x y)
  rcases le_total (dist x y) δ with he | he
  · have hw := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg he hb.le) hk
    linarith only [hv,hw,mul_nonneg hp (dist_nonneg (x := x) (y := y))]
  · have hy := hd.trans_le he
    have hw : K * dist x y ^ β ≤ L * dist x y := by
      have h₁ := Real.rpow_le_rpow_of_nonpos hd he (sub_nonpos.mpr hb')
      rw [Real.rpow_sub_one hy.ne',div_le_iff₀ hy] at h₁
      exact (mul_le_mul_of_nonneg_left h₁ hk).trans_eq (mul_assoc _ _ _).symm
    linarith only [hv,hw,mul_nonneg hk (Real.rpow_nonneg hd.le β)]

end Flows.Framework
