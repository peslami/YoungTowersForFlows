module

public import Flows.Anosov.Plante.PlanteSurface

/-! # Local sections of the integer level -/

@[expose] public section
open Manifold Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} (G : F.Integral) {b : Chart M} {i : ι} {p : M}

/-- Transverse chart.
Retain an ambient chart in which precisely one integer slice occurs. -/
structure Transverse where
  box : Chart M
  adapted : A.Adapted box
  e : Chart M
  n : ℤ
  inside : e.source ⊆ box.source
  same : ∀ q ∈ e.source, (e q).1 = (box q).1
  level : ∀ q ∈ e.source, q ∈ G.level 0 ↔ (e q).2 = n
  inverse : ∀ z ∈ e.target, ContMDiffAt Iᶜ I₃ 1 e.symm z

/-- Isolation of one integer.
Two distinct integer readings are separated by at least one. -/
theorem single_level (hi : p ∈ F.U i) {n : ℤ} (h : |G.f i p - n| < 1) :
    p ∈ G.level 0 ↔ G.f i p = n := by
  rw [G.level_iff hi]
  simp only [sub_zero]
  refine ⟨?_,fun he => ⟨n,he⟩⟩
  rintro ⟨m,hm⟩
  rw [hm] at h ⊢
  have ha : |m-n| < 1 := by exact_mod_cast h
  rw [abs_lt] at ha
  exact congrArg Int.cast (show m = n by omega)

/-- Choice of a transverse chart.
Restrict an ambient chart near the chosen integer reading. -/
theorem transverse (x : G.level 0) : ∃ d : G.Transverse, x.val ∈ d.e.source := by
  obtain ⟨i,hi⟩ := F.covers x.val
  obtain ⟨n,hn⟩ := (G.level_iff hi).mp x.property
  rw [sub_zero] at hn
  obtain ⟨b,hb,hp⟩ := A.hasBoxes x.val
  obtain ⟨e,he,hc,hd⟩ := G.ambient hb hp hi
  let S := {q | q ∈ F.U i ∧ |G.f i q - n| < 1 ∧ ContMDiffAt Iᶜ I₃ 1 e.symm (e q)}
  have hx : x.val ∈ interior S := by
    have hm : ContinuousAt (fun q => |G.f i q - n|) x.val :=
      ((G.smooth i _ hi).continuousAt.sub continuousAt_const).abs
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(F.openU i).mem_nhds hi,hm (gt_mem_nhds
      (show |G.f i x.val - n| < 1 by rw [hn,sub_self,abs_zero]; exact zero_lt_one)),
      (e.continuousAt he).tendsto.eventually hd] with q hq ha hu
    exact ⟨hq,ha,hu⟩
  refine ⟨⟨b,hb,e.restr S,n,fun q hq => (hc q hq.1).1,
    fun q hq => (show (e q).1 = (b q).1 by rw [(hc q hq.1).2]),?_,?_⟩,he,hx⟩
  · intro q hq
    obtain ⟨hi',h₁,_⟩ := (show q ∈ S from interior_subset hq.2)
    change q ∈ G.level 0 ↔ (e q).2 = n
    rw [(hc q hq.1).2]
    exact G.single_level hi' h₁
  intro z hz
  have h₁ := (e.restr S).map_target hz
  have hq : e.symm z ∈ S := interior_subset h₁.2
  have h₂ := hq.2.2
  rwa [e.right_inv hz.1] at h₂

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
