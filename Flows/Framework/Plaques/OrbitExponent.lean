module

public import Flows.Framework.Plaques.OrbitHolder

/-! # Balancing the two errors at the square root scale -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
    {f g : M → ℝ} {a b K L C β δ ζ r : ℝ} {p q : M}
variable [BorelSpace M]

/-- Unit segment interpolation. An estimate
quadratic in the scale for unit tests yields the corresponding
Hölder estimate. -/
theorem orbit_interpolate (hf : HolderControl f β K) (hk : 0 < K)
    (hb : 0 < β) (hb' : β ≤ 1) (hd : 0 < δ) (hs : δ ≤ 1)
    (h : ∀ g, UnitLip g → orbitDifference ψ g p q a b ≤ C * δ^2) :
    orbitDifference ψ f p q a b ≤ (8 + 8*C) * K^2 * (δ^β)^2 := by
  obtain ⟨hg,he⟩ := hf.approximate hb hb' hd hs
  have hl : 0 < K * δ ^ (β-1) := by positivity
  have hu := h _ (hg.unit hl)
  rw [orbit_scale _ _ _ _ _ _ (by positivity),div_le_iff₀ (by positivity)] at hu
  refine (orbit_compare hf hb hg he ψ p q a b).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  rw [Real.rpow_sub_one hd.ne']
  field_simp
  ring

/-- Hölder estimate for a pair of orbits.
Choose the square root of the original power bound. The common
constant is enlarged to a square for the profile estimates. -/
theorem orbit_holder (hf : HolderControl f β K) (hb : 0 < β) (hb' : β ≤ 1)
    (hc : 1 ≤ C) (hz : 0 < ζ) (hr : 0 < r) (hr' : r ≤ 1)
    (h : ∀ g, UnitLip g → orbitDifference ψ g p q a b ≤ C * r^ζ) :
    orbitDifference ψ f p q a b ≤ (4*C*K)^2 * r^(2*(ζ*β/2)) := by
  have hC : 0 < C := zero_lt_one.trans_le hc
  rcases hf.nonneg.eq_or_lt with he | hk
  · subst K
    have h₀ : f = fun _ => 0 := funext fun x => norm_le_zero_iff.mp (hf.bound x)
    simp [h₀,orbitDifference]
  let δ := Real.sqrt (r^ζ)
  have hd : 0 < δ := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hr _)
  have hs : δ ≤ 1 := Real.sqrt_le_iff.mpr
    ⟨zero_le_one,by simpa using Real.rpow_le_one hr.le hr' hz.le⟩
  have hδ : δ^2 = r^ζ := Real.sq_sqrt (Real.rpow_nonneg hr.le _)
  have he : (δ^β)^2 = r^(2*(ζ*β/2)) := by
    rw [← Real.rpow_two,← Real.rpow_mul hd.le,mul_comm β,Real.rpow_mul hd.le,
      Real.rpow_two,hδ,← Real.rpow_mul hr.le]
    congr 1
    ring
  refine (orbit_interpolate hf hk hb hb' hd hs (C := C) (by rwa [hδ])).trans ?_
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

end Flows.Framework
