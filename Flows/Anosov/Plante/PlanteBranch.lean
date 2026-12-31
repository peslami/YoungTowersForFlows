module

public import Flows.Anosov.Plante.PlanteAxis

/-! # Derivative bounds along one axis -/

@[expose] public section
open Set Filter Metric AffineMap
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
section
open Transverse
variable (d e : G.Transverse) (a : Axis) {u v : ℝ × ℝ}

/-- Scaling on the axis.
Use homogeneity of the length and the coordinate unit vector. -/
theorem Transverse.unit_scale (x : G.level 0) (h : a.label v = 0) :
    length A d.box x.val v = ‖v‖ * length A d.box x.val a.unit := by
  obtain ⟨r,he,hr⟩ := a.parallel h
  rw [hr,he,length_smul]

/-- Uniform unit bounds.
Take extrema of the positive continuous length on a compact set. -/
theorem Transverse.unit_bounds {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hn : K.Nonempty)
    (hd : K ⊆ d.domain) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u ∈ K,
      c ≤ length A d.box (d.point u).val a.unit ∧
      length A d.box (d.point u).val a.unit ≤ C := by
  let f := fun u => length A d.box (d.point u).val a.unit
  have hp (u) (hu : u ∈ K) : 0 < f u := by
    apply length_pos d.adapted (d.inside (d.chart.map_target (hd hu)))
    exact norm_ne_zero_iff.mp (by rw [a.dist_unit]; exact one_ne_zero)
  have hc : ContinuousOn f K := by
    intro u hu
    exact ((length_continuous d.adapted (d.inside (d.chart.map_target (hd hu))) a.unit).comp (f := fun v => (d.point v).val)
      (d.point_regular (hd hu)).continuousAt).continuousWithinAt
  obtain ⟨x,hx,h₁⟩ := hK.exists_isMinOn hn hc
  obtain ⟨y,hy,h₂⟩ := hK.exists_isMaxOn hn hc
  exact ⟨f x,f y,hp _ hx,hp _ hy,fun _ hu => ⟨h₁ hu,h₂ hu⟩⟩

/-- Small coordinate derivatives.
Apply hyperbolicity with uniform comparison of lengths in the two charts. -/
theorem Transverse.derivative_small {K L : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hn : K.Nonempty) (hd : K ⊆ d.domain)
    (hL : IsCompact L) (hm : L.Nonempty) (he : L ⊆ e.domain)
    {ε R : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ K, G.moveInt (a.step n) (d.point u) ∈ e.chart.source →
      d.transition e (a.step n) u ∈ L → ∀ v, a.label v = 0 → ‖v‖ ≤ R →
      ‖fderiv ℝ (d.transition e (a.step n)) u v‖ ≤ ε := by
  obtain ⟨_,C,_,hC,h₁⟩ := d.unit_bounds a hK hn hd
  obtain ⟨c,_,hc,_,h₂⟩ := e.unit_bounds a hL hm he
  obtain ⟨B,b,hB,hb,h⟩ := G.hyperbolic
  have ht : Tendsto (fun n : ℕ => B * Real.exp (-b*(n:ℝ)) * (R*C)) atTop (𝓝 0) := by
    have hs := Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hb))
    simpa only [Function.comp_apply,mul_zero,zero_mul] using (hs.const_mul B).mul_const (R*C)
  filter_upwards [ht.eventually (gt_mem_nhds (mul_pos hε hc))]
    with n hu u hu₁ hv hw v h₃ h₄
  have hi : 0 ≤ a.step n ∧ v.1 = 0 ∨ a.step n ≤ 0 ∧ v.2 = 0 := by
    cases a
    · exact Or.inl ⟨Int.natCast_nonneg n,h₃⟩
    exact Or.inr ⟨neg_nonpos.mpr (Int.natCast_nonneg n),h₃⟩
  have hj : |((a.step n):ℝ)| = n := by cases a <;> simp [Axis.step]
  have hk := h d e (a.step n) u (hd hu₁) hv v hi
  rw [hj,d.unit_scale a _ h₃,e.unit_scale a _ (d.axis_deriv e _ a (hd hu₁) hv h₃)] at hk
  have hl := (h₂ _ hw).1
  rw [show e.point (d.transition e (a.step n) u) = _ from e.chart.left_inv hv] at hl
  have hq : ‖v‖ * length A d.box (d.point u).val a.unit ≤ R*C :=
    (mul_le_mul_of_nonneg_left (h₁ u hu₁).2 (norm_nonneg v)).trans
      (mul_le_mul_of_nonneg_right h₄ hC.le)
  exact (mul_le_mul_iff_left₀ hc).mp ((mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans
    (hk.trans ((mul_le_mul_of_nonneg_left hq (by positivity)).trans (le_of_lt hu))))

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
