module

public import Flows.Anosov.Geometry.Atlas
public import Flows.Anosov.Geometry.Center

/-! # Hölder derivatives of the projected invariant lines -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Normal
open Flows.Anosov.Charts
local notation "I₃" => 𝓘(ℝ, Space)
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {L K : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}
    {b d : Chart M} {p : M} {η C t : ℝ} {i j : ι} {x : Coordinates}

/-- Value at a chart point.
Cancel the inverse chart on its source. -/
theorem value_eq (A : Flow M) (L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x))
    (hp : p ∈ b.source) : value A L b (b p) = field A L b p := by
  rw [value,b.left_inv hp]

/-- Inverse time identity.
Return along the same orbit. -/
theorem undo (A : Flow M) (t : ℝ) (p : M) : A.act t (A.act (-t) p) = p := by
  rw [A.add,add_neg_cancel,A.zero]

/-- Invariance in the atlas.
The initial slope determines the final slope on a whole neighborhood. -/
theorem Atlas.update (H : Atlas A L K ι) (h : Center A L K η C t)
    (hx : x ∈ closure (H.U i))
    (hp : A.act (-t) ((H.b i).symm x) ∈ (H.b j).source)
    (hu : backward A (H.b j) (H.b i) t x ∈ H.U j) :
    let B := backward A (H.b j) (H.b i) t
    let F := expression A (H.b j) (H.b i) t
    (∀ᶠ y in 𝓝 x, B y ∈ H.U j) ∧
    ∀ᶠ y in 𝓝 x, value A L (H.b i) y = F (B y,value A L (H.b j) (B y)) := by
  have ht := H.target i hx
  have hc := (H.b i).symm.continuousAt ht
  have hs := (A.spatial (-t) ((H.b i).symm x)).continuousAt.comp hc
  have he := ((backward_regular A (H.smooth j) (H.smooth i) ht hp).continuousAt).eventually
    ((H.openU j).mem_nhds hu)
  refine ⟨he,?_⟩
  filter_upwards [he,hs.eventually ((H.b j).open_source.mem_nhds hp),
    hc.eventually (H.aligned i _ hx)] with y hy hp' hy'
  let q := A.act (-t) ((H.b i).symm y)
  change A.act (-t) ((H.b i).symm y) ∈ (H.b j).source at hp'
  have h₀ : Aligned A (H.b j) L K q := by
    have h' := (H.aligned j _ (subset_closure hy)).self_of_nhds
    unfold backward at h'
    rw [(H.b j).left_inv hp'] at h'
    exact h'
  have h₁ : Aligned A (H.b i) L K (A.act t q) := by
    unfold q
    rw [undo]
    exact hy'
  have e := (h q _ _ (H.smooth j) (H.smooth i) h₀ h₁).1
  unfold q at e
  rw [undo] at e
  dsimp only [backward]
  rw [value_eq A L hp']
  exact e

/-- Pointwise graph data.
Choose the source chart after applying the inverse time map and verify the margins. -/
theorem Atlas.data (H : Atlas A L K ι)
    (hL : letI := A.smooth; LineField L)
    (he : 0 < η) (he' : η ≤ 1) (hC : 1 ≤ C)
    (hc : ∀ i, Comparison A (H.b i) (closure (H.U i)) C)
    (h : Center A L K η ((2*(C)^2)^2) t)
    (hx : x ∈ closure (H.U i)) :
    ∃ j B F a c, Data H.U (fun i => value A L (H.b i)) η i j x B F a c := by
  let p := A.act (-t) ((H.b i).symm x)
  obtain ⟨j,hp,hu⟩ := H.covers p
  let B := backward A (H.b j) (H.b i) t
  let F := expression A (H.b j) (H.b i) t
  have hs : Aligned A (H.b j) L K p := by
    have h' := (H.aligned j _ (subset_closure hu)).self_of_nhds
    rw [(H.b j).left_inv hp] at h'
    exact h'
  have ht : Aligned A (H.b i) L K (A.act t p) := by
    unfold p
    rw [undo]
    exact (H.aligned i _ hx).self_of_nhds
  obtain ⟨_,hf,hl,hk⟩ := h p _ _ (H.smooth j) (H.smooth i) hs ht
  obtain ⟨a,c,ha,ha',hc',h₁,h₂⟩ := margin he he' (show 1 ≤ (C)^2 by nlinarith)
    (A.backNorm_nonneg t p) (abs_nonneg _) hl hk
  obtain ⟨hr,hup⟩ := H.update h hx hp hu
  have hxy := H.target i hx
  refine ⟨j,B,F,a,c,backward_regular A (H.smooth j) (H.smooth i) hxy hp,
    ?_,hr,?_,hup,ha,?_,?_,h₁,h₂⟩
  · change ContDiffAt ℝ 2 F (H.b j p,value A L (H.b j) (H.b j p))
    rw [value_eq A L hp]
    exact hf
  · have h₀ := field_continuous (H.smooth j) hs hL
    have h' : ContinuousAt (field A L (H.b j)) ((H.b j).symm (H.b j p)) := by
      rw [(H.b j).left_inv hp]
      exact h₀
    exact h'.comp ((H.b j).symm.continuousAt ((H.b j).map_source hp))
  · change |deriv (fun s => F (H.b j p,s)) (value A L (H.b j) (H.b j p))| < c
    rw [value_eq A L hp]
    exact hc'
  · exact (backward_norm A (H.smooth j) (H.smooth i) hxy hp
      (zero_le_one.trans hC) (hc j) (hc i) (subset_closure hu) hx).trans_lt ha'

/-- Regular projected line.
Use one Hölder exponent and uniform bounds in a finite aligned atlas. -/
def RegularLine (A : Flow M) (L K : ∀ x : M, Submodule ℝ (TangentSpace I₃ x))
    (η : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (H : Atlas A L K ι) (C D : ℝ),
    0 ≤ C ∧ 0 ≤ D ∧ ∀ i, ∀ x ∈ H.U i,
    let f := value A L (H.b i)
    (DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ C) ∧
      ∀ y ∈ H.U i, ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ D * ‖x-y‖^η

/-- Regularity in either time direction.
Choose the time after fixing the comparison constant of the atlas. -/
theorem regular_line (A : Flow M) (hL : letI := A.smooth; LineField L)
    (hb : ∀ p, ∃ b : Chart M, Smooth b ∧ ∀ᶠ x in 𝓝 p, Aligned A b L K x)
    (he : 0 < η) (he' : η ≤ 1) (h : ∀ C : ℝ, 0 < C → ∃ t, Center A L K η C t) :
    RegularLine A L K η := by
  obtain ⟨ι,hi,H⟩ := atlas A hb
  let := hi
  obtain ⟨C,hC,hc⟩ := H.some.comparison
  obtain ⟨t,ht⟩ := h ((2*(C)^2)^2) (by have := zero_lt_one.trans_le hC; positivity)
  exact ⟨ι,hi,H.some,Charts.invariant H.some.openU H.some.compact he he'
    (fun _ _ hx => H.some.data hL he he' hC hc ht hx)⟩

/-- For Lemma 11.1. Projected line fields.
The unstable and stable directions have one common positive exponent
for their derivatives in smooth transverse frames. -/
theorem regular_lines (A : Flow M) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      RegularLine A A.unstable A.stable η ∧ RegularLine A A.stable A.unstable η := by
  obtain ⟨η,he,he',h⟩ := centers A
  refine ⟨η,he,he',?_,?_⟩
  · refine regular_line A A.unstable_line (fun p => (cover A p).1) he he'.le ?_
    intro C hC
    obtain ⟨n,_,hn,_⟩ := (h C hC).exists
    exact ⟨n,hn⟩
  · refine regular_line A A.stable_line (fun p => (cover A p).2) he he'.le ?_
    intro C hC
    obtain ⟨n,_,_,hn⟩ := (h C hC).exists
    exact ⟨-n,hn⟩

end Flows.Anosov.Flow.Normal
