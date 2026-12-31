module

public import Flows.Anosov.RelativeMotion.RelativeCircuitBound

/-! # Contraction in the terminal chart -/

@[expose] public section
open Set Real Metric MeasureTheory Manifold Filter Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Flow.Adapted
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {s : Finset (Box A)} {U V : Box A} {p : M} {z : Coordinates} {T : ℝ}

/-- Chart bound.
Choose a core chart with a common differential bound. -/
theorem chart_bound (hc : ∀ p : M, ∃ U ∈ s, p ∈ U.core) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : M, ∃ U ∈ s, p ∈ U.core ∧
      ∀ v : TangentSpace I₃ p, ‖chartVector U.b p v‖ ≤ C * A.len p v := by
  let := A.smooth
  let := A.compact
  let P := fun C : ℝ => fun _ : ℝ => fun p : M =>
    ∃ U ∈ s, p ∈ U.core ∧ ∀ v : TangentSpace I₃ p,
      ‖chartVector U.b p v‖ ≤ C * A.len p v
  have hh : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ x in 𝓝 (0:ℝ), ∀ p ∈ (univ : Set M), P C x p := by
    apply Charts.uniform isCompact_univ
    · rintro C D h _ p ⟨U,hU,hp,hb⟩
      let := A.metric
      exact ⟨U,hU,hp,fun v => (hb v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩
    intro p _
    obtain ⟨U,hU,hp⟩ := hc p
    let g := fun w : TangentBundle I₃ M => ‖chartVector U.b w.1 w.2‖
    have hg : ContinuousAt g ⟨p,0⟩ := by
      have h := (U.adapted.2.1.contMDiffAt (U.b.open_source.mem_nhds hp.1)).continuousAt_tangentMap
        (by decide) (x₀ := ⟨p,0⟩)
      exact ((tangentBundleModelSpaceHomeomorph Iᶜ).continuous.continuousAt.comp h).snd.norm
    obtain ⟨C,_,hb⟩ := Heights.scale A p g (by
        intro y
        have hz : chartVector U.b y 0 = 0 := map_zero (mfderiv I₃ Iᶜ U.b y)
        exact (congrArg norm hz).trans (norm_zero))
      (by
        intro y t ht v
        have h : chartVector U.b y (t • v) = t • chartVector U.b y v := map_smul _ _ _
        simp only [g,h,norm_smul,Real.norm_eq_abs,abs_of_pos ht]) hg
    refine ⟨C,?_⟩
    filter_upwards [tendsto_snd (U.open_core.mem_nhds hp),tendsto_snd.eventually hb] with q hq h
    exact ⟨U,hU,hq,h⟩
  obtain ⟨C,hC,h⟩ := hh
  exact ⟨C,hC,fun p => h.self_of_nhds p (mem_univ p)⟩

/-- Small terminal vector.
Contract a stable or unstable vector in the appropriate time direction. -/
theorem small_vector (hc : ∀ p : M, ∃ U ∈ s, p ∈ U.core)
    {v : TangentSpace I₃ p} (hv : v ∈ A.stable p ∨ v ∈ A.unstable p) :
    ∃ T : ℝ, ∃ V ∈ s, A.act T p ∈ V.core ∧
      ‖chartVector V.b (A.act T p) (A.push T p v)‖ < 1/8 := by
  obtain ⟨C,hC,h⟩ := chart_bound hc
  obtain ⟨K,c,hK,hc',ht⟩ := Plante.rates A
  have hd : Tendsto (fun t : ℝ => C * (K*exp (-c*t) * A.len p v)) atTop (𝓝 0) := by
    have he := tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (neg_neg_of_pos hc'))
    simpa only [Function.comp_def,id_eq,mul_comm _ (-c),mul_zero,zero_mul] using
      ((he.const_mul K).mul_const (A.len p v)).const_mul C
  obtain ⟨t,ht',hl⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hd.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)))).exists
  obtain ⟨T,hT⟩ : ∃ T, A.len (A.act T p) (A.push T p v) ≤ K*exp (-c*t)*A.len p v := by
    rcases hv with hv|hv
    · exact ⟨t,(ht t ht').1.2 _ _ hv⟩
    exact ⟨-t,(ht t ht').2.2 _ _ hv⟩
  obtain ⟨V,hV,hp,hb⟩ := h (A.act T p)
  exact ⟨T,V,hV,hp,(hb _).trans_lt ((mul_le_mul_of_nonneg_left hT
    (zero_le_one.trans hC)).trans_lt hl)⟩

end Flows.Anosov.Relative
