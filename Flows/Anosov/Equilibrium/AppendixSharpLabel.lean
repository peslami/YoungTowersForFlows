module

public import Flows.Anosov.Equilibrium.AppendixUnitCovector

/-! # Scalar estimates above and below near an unstable direction -/

@[expose] public section
open Set Manifold Real Metric Filter Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {p : M} {f : M → ℝ}

set_option backward.isDefEq.respectTransparency false in
/-- Continuity of the scalar differential.
Use the real tangent model to evaluate the magnitude. -/
theorem scalar_continuous (A : Flow M) (hf : ContMDiffAt I₃ I₁ 1 f p)
    (v : TangentSpace I₃ p) :
    letI := A.smooth
    ContinuousAt (fun z : TangentBundle I₃ M => @abs ℝ _ _ (mfderiv I₃ I₁ f z.1 z.2)) ⟨p,v⟩ := by
  let := A.smooth
  have h := hf.continuousAt_tangentMap (by decide) (x₀ := ⟨p,v⟩)
  exact ((tangentBundleModelSpaceHomeomorph I₁).continuous.continuousAt.comp h).snd.abs

set_option backward.isDefEq.respectTransparency false in
/-- A nearly isometric scalar coordinate along the unstable line.
Estimate the differential from above on the entire fiber and from below along
the line field using a continuous local section. -/
theorem Adapted.sharp_label_at {l k : ℝ} (hl : l < 1) (hk : 1 < k) {b : Chart M} (hb : A.Adapted b) (hp : p ∈ b.source) :
    ∃ f : M → ℝ, ∀ᶠ q in 𝓝 p, ContMDiffAt I₃ I₁ 1 f q ∧
      (∀ w, @abs ℝ _ _ (mfderiv I₃ I₁ f q w) ≤ k * A.len q w) ∧
      ∀ w ∈ A.unstable q, l * A.len q w ≤ @abs ℝ _ _ (mfderiv I₃ I₁ f q w) := by
  let := A.smooth
  obtain ⟨S,v,ho,hs,hc,h⟩ := A.unstable_line p
  obtain ⟨f,hf,hg,he⟩ := hb.scalar_at hp (h p hs).1
  let F := fun z : TangentBundle I₃ M => @abs ℝ _ _ (mfderiv I₃ I₁ f z.1 z.2)
  have hh (q : M) (t : ℝ) (w : TangentSpace I₃ q) :
      F ⟨q,t • w⟩ = |t| * F ⟨q,w⟩ := by
    simp only [F,map_smul]
    exact abs_mul t _
  have hb' := A.fiber_bound p F (A.scalar_continuous hf.self_of_nhds)
    (fun q t ht w => by rw [hh,abs_of_nonneg ht]) hg hk
  have hv := hc.continuousAt (ho.mem_nhds hs)
  have ht := (A.scalar_continuous hf.self_of_nhds (v p)).comp
    (f := fun x => (⟨x,v x⟩ : TangentBundle I₃ M)) hv
  have hl : l * A.len p (v p) < F ⟨p,v p⟩ := by
    have hn := A.len_pos _ (h _ hs).1
    simp only [F,he,abs_of_pos hn]
    exact mul_lt_of_lt_one_left hn hl
  refine ⟨f,?_⟩
  filter_upwards [hf,hb',ho.mem_nhds hs,
    ((A.len_continuous hv).const_mul (l : ℝ)).eventually_lt ht hl] with q hq hq' hu hk
  refine ⟨hq,hq',?_⟩
  intro w hw
  rw [(h q hu).2] at hw
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hw
  change _ ≤ F ⟨q,t • v q⟩
  rw [hh,A.len_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hk.le (abs_nonneg _)

/-- Fixed comparison for a factor of two. -/
theorem Adapted.sharp_label {b : Chart M} (hb : A.Adapted b) (hp : p ∈ b.source) :
    ∃ f : M → ℝ, ∀ᶠ q in 𝓝 p, ContMDiffAt I₃ I₁ 1 f q ∧
      (∀ w, @abs ℝ _ _ (mfderiv I₃ I₁ f q w) ≤ 6/5 * A.len q w) ∧
      ∀ w ∈ A.unstable q, 4/5 * A.len q w ≤ @abs ℝ _ _ (mfderiv I₃ I₁ f q w) :=
  hb.sharp_label_at (by norm_num) (by norm_num) hp

end Flows.Anosov.Flow
