module

public import ErgodicTheory.Spectral.DelayNets
public import Flows.Framework.InvariantDensity.HolderSubsequence

/-! # Finite approximations from pointwise convergence

On a separable space a common Hölder bound gives a pointwise
convergent subsequence. For the second norm, dominated convergence
on successive differences excludes every separated sequence. -/

@[expose] public section
open MeasureTheory Set Filter Function Topology
noncomputable section
namespace Flows.Framework.TimeMeans
variable {I E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- Finite approximations by subsequence selection.
Without a finite approximation one could choose a sequence
whose members remain separated from all their predecessors. -/
theorem HasL2Nets.of_subsequence {F : I → E → ℝ}
    (hs : ∀ u : ℕ → I, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => lpNorm (F (u (φ (n+1))) - F (u (φ n))) 2 μ) atTop (𝓝 0)) :
    HasL2Nets μ F := by
  intro δ hδ
  by_contra! hn
  obtain ⟨u,hu⟩ := seq_of_forall_finite_exists
    (P := fun i S => ∀ k ∈ S, δ < lpNorm (F i - F k) 2 μ) hn
  obtain ⟨φ,hφ,ht⟩ := hs u
  obtain ⟨n,h⟩ := (ht.eventually_lt_const hδ).exists
  exact h.not_ge (hu _ (u (φ n)) (mem_image_of_mem u (hφ n.lt_succ_self))).le

/-- Passage to the second norm.
The majorant is fixed throughout the family and its square
is integrable. No measurability of the pointwise limit is needed. -/
theorem HasL2Nets.of_pointwise {F : I → E → ℝ} {b : E → ℝ}
    (hm : ∀ i, Measurable (F i)) (hi : Integrable (fun x => b x ^ 2) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, |F i x| ≤ b x)
    (hs : ∀ u : ℕ → I, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : E → ℝ,
      ∀ᵐ x ∂μ, Tendsto (fun n => F (u (φ n)) x) atTop (𝓝 (v x))) :
    HasL2Nets μ F := by
  apply HasL2Nets.of_subsequence
  intro u
  obtain ⟨φ,hφ,v,hv⟩ := hs u
  refine ⟨φ,hφ,?_⟩
  let g := fun n : ℕ => F (u (φ (n+1))) - F (u (φ n))
  have hg (n) : Measurable (g n) := (hm _).sub (hm _)
  have ht : Tendsto (fun n => ∫ x, g n x ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := μ)]
    apply tendsto_integral_of_dominated_convergence (F := fun n x => g n x ^ 2)
      (fun x => 4 * b x ^ 2) (fun n => ((hg n).pow_const 2).aestronglyMeasurable)
      (hi.const_mul _)
    · intro n
      filter_upwards [hb (u (φ (n+1))),hb (u (φ n))] with x hx hy
      have hu : |g n x| ≤ b x + b x := (abs_sub _ _).trans (add_le_add hx hy)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_abs (g n x),abs_nonneg (g n x)]
    filter_upwards [hv] with x hx
    have hx' := ((hx.comp (tendsto_add_atTop_nat 1)).sub hx).pow 2
    simpa [g] using hx'
  have he (n) : lpNorm (g n) 2 μ = Real.sqrt (∫ x, g n x ^ 2 ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (hg n).aestronglyMeasurable,Real.sqrt_eq_rpow]
    simp [Real.norm_eq_abs,sq_abs]
  change Tendsto (fun n => lpNorm (g n) 2 μ) atTop (𝓝 0)
  simp_rw [he]
  simpa only [Real.sqrt_zero] using ht.sqrt

variable {X : Type*} [MetricSpace X] {B γ : ℝ}

/-- Hölder bound on future and height.
Use the smaller exponent on distances at most one and
the uniform bound on larger distances. -/
theorem profile_holder {v : X → ℝ → ℝ} (hB : 0 ≤ B) (hγ : 0 < γ)
    (hb : ∀ x s, |v x s| ≤ B)
    (hx : ∀ x y s, |v x s - v y s| ≤ B * dist x y ^ γ)
    (hs : ∀ x s t, |s-t| ≤ 1 → |v x s - v x t| ≤ B * |s-t|)
    (p q : X × ℝ) :
    |uncurry v p - uncurry v q| ≤ 2*B * dist p q ^ min γ 1 := by
  have he : 0 < min γ 1 := lt_min hγ one_pos
  by_cases h : p = q
  · subst q
    rw [sub_self,abs_zero]
    positivity
  have hp := dist_pos.mpr h
  by_cases hd : dist p q ≤ 1
  · have h₁ : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have h₂ : |p.2-q.2| ≤ dist p q := by rw [← Real.dist_eq]; exact le_max_right _ _
    have h₃ := (Real.rpow_le_rpow dist_nonneg h₁ hγ.le).trans
      (Real.rpow_le_rpow_of_exponent_ge hp hd (min_le_left γ 1))
    have h₄ : |p.2-q.2| ≤ dist p q ^ min γ 1 := h₂.trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hp hd (min_le_right γ 1))
    refine (abs_sub_le _ (v q.1 p.2) _).trans ?_
    rw [two_mul,add_mul]
    exact add_le_add ((hx _ _ _).trans (mul_le_mul_of_nonneg_left h₃ hB))
      ((hs _ _ _ (h₂.trans hd)).trans (mul_le_mul_of_nonneg_left h₄ hB))
  exact (abs_sub _ _).trans ((add_le_add (hb _ _) (hb _ _)).trans
    ((two_mul B).symm.le.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (le_of_not_ge hd) he.le))))

/-- Pointwise extraction for profiles.
One subsequence works at every future and every height. -/
theorem profile_subsequence [TopologicalSpace.SeparableSpace X] [Nonempty X]
    (v : ℕ → X → ℝ → ℝ) (hB : 0 ≤ B) (hγ : 0 < γ)
    (hb : ∀ n x s, |v n x s| ≤ B)
    (hx : ∀ n x y s, |v n x s - v n y s| ≤ B * dist x y ^ γ)
    (hs : ∀ n x s t, |s-t| ≤ 1 → |v n x s - v n x t| ≤ B * |s-t|) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : X → ℝ → ℝ,
      ∀ x s, Tendsto (fun n => v (φ n) x s) atTop (𝓝 (u x s)) := by
  obtain ⟨φ,hφ,u,hu⟩ := holder_subsequence (D := 2*B) (fun n => uncurry (v n))
    (lt_min hγ one_pos)
    (fun n p => abs_le.mp ((hb n p.1 p.2).trans (by linarith)))
    (fun n => profile_holder hB hγ (hb n) (hx n) (hs n))
  exact ⟨φ,hφ,curry u,fun x s => hu (x,s)⟩

end Flows.Framework.TimeMeans
end
