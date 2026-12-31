module

public import Flows.Anosov.RelativeMotion.RelativeCoefficients

/-! # Differences of increments -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {s : Finset (Box A)} {U : Box A} {C η x y u v : ℝ}

/-- Two square estimates.
Combine the two separate bounds into a product. -/
theorem either_power {E a b : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 < η)
    (hx : E ≤ C * a^(2*η)) (hy : E ≤ C * b^(2*η)) :
    E ≤ C * a^η * b^η := by
  rw [two_mul,Real.rpow_add_of_nonneg ha he.le he.le] at hx
  rw [two_mul,Real.rpow_add_of_nonneg hb he.le he.le] at hy
  rw [mul_assoc]
  rcases le_total a b with h|h
  · exact hx.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha h he.le) (by positivity)) hC)
  exact hy.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb h he.le) (by positivity)) hC)

/-- Cross difference.
Use two applications of the stronger Hölder bound. -/
theorem cross_bound (hC : 0 ≤ C) (he : 0 < η) {f : ℝ → ℝ → ℝ}
    (hf : ∀ a ∈ full U, ∀ b ∈ full U, |f a.1 a.2 - f b.1 b.2| ≤ C * dist a b ^ (2*η))
    (hx : x ∈ labels U) (hu : u ∈ labels U) (hy : y ∈ labels U) (hv : v ∈ labels U) :
    |f u y - f x y - (f u v - f x v)| ≤ 2*C*dist u x ^ η*dist y v ^ η := by
  apply either_power (by positivity) dist_nonneg dist_nonneg he
  · have h₁ := hf (u,y) ⟨hu,hy⟩ (x,y) ⟨hx,hy⟩
    have h₂ := hf (u,v) ⟨hu,hv⟩ (x,v) ⟨hx,hv⟩
    simp only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at h₁ h₂
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have h₁ := hf (u,y) ⟨hu,hy⟩ (u,v) ⟨hu,hv⟩
  have h₂ := hf (x,y) ⟨hx,hy⟩ (x,v) ⟨hx,hv⟩
  simp only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at h₁ h₂
  rw [show f u y - f x y - (f u v - f x v) = f u y - f u v - (f x y - f x v) by ring]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- Compatible exponents.
Choose the working exponent and twice that exponent simultaneously. -/
theorem two_exponents (hn : s.Nonempty) (hc : ∀ p : M, ∃ V ∈ s, p ∈ V.core)
    (hd : ∀ V ∈ s, ∀ p ∈ V.outerBox, DiskAt A η V.b p) (he : 0 < η) (he' : η ≤ 1)
    {a : ℝ} (ha : 0 < a) :
    ∃ α C : ℝ, 0 < α ∧ α < a ∧ 0 < C ∧ Coefficients s α C ∧ Coefficients s (2*α) C := by
  obtain ⟨C,hC,h⟩ := coefficients hn hc hd he he'
  have ht : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hu : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hu.const_mul (2:ℝ)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos (by norm_num : (0:ℝ) < 2) ht
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), t < a := (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds
  obtain ⟨α,h₁,h₂,h₃,h₄⟩ := (hp.and (hl.and (h.and (ht.eventually h)))).exists
  exact ⟨α,C,h₁,h₂,hC,h₃,h₄⟩

end Flows.Anosov.Relative
