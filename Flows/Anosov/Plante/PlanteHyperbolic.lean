module

public import Flows.Anosov.Plante.PlanteNorm

/-! # Hyperbolicity of the return on the section -/

@[expose] public section
open Manifold Set Filter Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral} {b : Chart M} {i : ι} {p : M}
open Adapted

/-- Lower bound for positive increments.
Use the upper bound on the speed. -/
theorem time_lower (G : F.Integral) (x : M) {s : ℝ} (hs : 0 ≤ s) :
    s/G.D ≤ G.time x s := by
  have h : 0 ≤ G.time x s :=
    (G.elapsed_strict x).le_iff_le.mp (by rw [G.elapsed_zero,G.time_spec]; exact hs)
  have he := (G.elapsed_bounds x h).2
  rw [G.elapsed_zero,G.time_spec,sub_zero,sub_zero] at he
  exact (div_le_iff₀ (zero_lt_one.trans_le G.lower)).mpr he

/-- Upper bound for negative increments.
Reverse the endpoints in the speed estimate. -/
theorem time_upper (G : F.Integral) (x : M) {s : ℝ} (hs : s ≤ 0) :
    -s/G.D ≤ -G.time x s := by
  have h : G.time x s ≤ 0 :=
    (G.elapsed_strict x).le_iff_le.mp (by rw [G.elapsed_zero,G.time_spec]; exact hs)
  have he := (G.elapsed_bounds x h).2
  rw [G.elapsed_zero,G.time_spec,zero_sub,zero_sub] at he
  exact (div_le_iff₀ (zero_lt_one.trans_le G.lower)).mpr he

section
open Transverse
variable (d e : G.Transverse) (n : ℤ) {u : ℝ × ℝ}

/-- Derivative on strong representatives.
Identify the lifted derivative with the fixed time tangent map. -/
theorem Transverse.lift_deriv (hu : u ∈ d.domain) (hv : G.moveInt n (d.point u) ∈ e.chart.source)
    (v : ℝ × ℝ) :
    let x := (d.point u).val
    let t := G.time x n
    ∃ w : TangentSpace I₃ x, A.θ x w = 0 ∧
      (chartVector d.box x w).1 = v ∧
      (chartVector e.box (A.act t x) (A.push t x w)).1 = fderiv ℝ (d.transition e n) u v := by
  intro x t
  have hx : x ∈ d.box.source := d.inside (d.chart.map_target hu)
  have hy : A.act t x ∈ e.box.source := e.inside hv
  obtain ⟨w,hw,h₁,h₂⟩ := project_vector d.adapted hx
    (mfderiv I₂ I₃ (fun v => (d.point v).val) u v) t
  exact ⟨w,hw,h₁.trans (d.point_deriv hu v),
    (h₂ e.box e.adapted hy).trans (d.transition_deriv e n hu hv v).symm⟩

end

/-- Uniform contraction on both axes.
Use the stable line forwards and the unstable line backwards. -/
theorem hyperbolic (G : F.Integral) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (d e : G.Transverse) (n : ℤ)
      (u : ℝ × ℝ), u ∈ d.domain → G.moveInt n (d.point u) ∈ e.chart.source →
      ∀ v : ℝ × ℝ, (0 ≤ n ∧ v.1 = 0) ∨ (n ≤ 0 ∧ v.2 = 0) →
      length A e.box (G.moveInt n (d.point u)).val (fderiv ℝ (d.transition e n) u v) ≤
        K * Real.exp (-c*|(n:ℝ)|) * length A d.box (d.point u).val v := by
  obtain ⟨K,c,hK,hc,h⟩ := Plante.rates A
  have hD := zero_lt_one.trans_le G.lower
  refine ⟨K,c/G.D,hK,div_pos hc hD,fun d e n u hu hv v ha => ?_⟩
  let x := (d.point u).val
  let t := G.time x n
  have hx : x ∈ d.box.source := d.inside (d.chart.map_target hu)
  have hy : A.act t x ∈ e.box.source := e.inside hv
  obtain ⟨w,hw,h₁,h₂⟩ := d.lift_deriv e n hu hv v
  change (chartVector d.box x w).1 = v at h₁
  have hi : A.θ (A.act t x) (A.push t x w) = 0 := (A.θ_invariant t x w).trans hw
  have hs := length_of d.adapted hx hw
  have he := length_of e.adapted hy hi
  rw [h₁] at hs
  rw [h₂] at he
  change length A e.box (A.act t x) _ ≤ _
  rw [he,hs]
  have hn : 0 ≤ A.len x w := by let := A.metric; exact norm_nonneg _
  have aux (r : ℝ) (hr : |(n:ℝ)|/G.D ≤ r) :
      K * Real.exp (-c*r) * A.len x w ≤ K * Real.exp (-(c/G.D)*|(n:ℝ)|) * A.len x w := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hK.le) hn
    convert mul_le_mul_of_nonpos_left hr (neg_nonpos.mpr hc.le) using 1
    ring
  rcases ha with ⟨hn,hv⟩|⟨hn,hv⟩
  · have hnn : (0:ℝ) ≤ n := by exact_mod_cast hn
    have hr : |(n:ℝ)|/G.D ≤ t := by rw [abs_of_nonneg hnn]; exact G.time_lower x hnn
    have ht : 0 ≤ t := (div_nonneg (abs_nonneg _) hD.le).trans hr
    have hmem := (d.adapted.stable (v := w) hx).mpr ⟨hw,by rw [h₁,hv]⟩
    exact ((h t ht).1.2 x w hmem).trans (aux t hr)
  have hnn : (n:ℝ) ≤ 0 := by exact_mod_cast hn
  have hr : |(n:ℝ)|/G.D ≤ -t := by rw [abs_of_nonpos hnn]; exact G.time_upper x hnn
  have ht : 0 ≤ -t := (div_nonneg (abs_nonneg _) hD.le).trans hr
  have hmem := (d.adapted.unstable (v := w) hx).mpr ⟨hw,by rw [h₁,hv]⟩
  have h₃ := (h (-t) ht).2
  rw [neg_neg] at h₃
  exact (h₃.2 x w hmem).trans (aux (-t) hr)

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
