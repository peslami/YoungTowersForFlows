import Flows.Billiards3D.Visibility.SimpleContact
/-! # A cone over rays with two tangencies before the first strict impact

The first point of contact can be recovered by reversing direction at the
earlier tangency and tracing to the source sphere. Tangency to any further
sphere on the straight line suffices for the exceptional parameter bound.
-/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Visibility
open Curvature Pencil Passage
local notation "X" => E3 × E3
variable {T : Table} {b c : Label T} {m : Fin T.k} {u v w x : X} {s t : ℝ}

def emit (m : Fin T.k) (b : Label T) (w v : X) :=
  ray w ⟪direct v.1,v.2⟫ (pack T m v (before T m (source b v)))

def exceptionalSource (m : Fin T.k) (b : Label T) : Set (X) :=
  {v | v.1 ≠ 0 ∧ frame v ≠ 0 ∧ ¬ NoMore T (source b v) ∧
    DifferentiableAt ℝ (before T m) (source b v)}

theorem emitted_null (m : Fin T.k) (b : Label T) (w : X) :
    ∀ᵐ v ∂vol6, v ∉ emit m b w '' exceptionalSource m b := by
  have h : vol6 (exceptionalSource m b) = 0 := by
    have hh : ∀ᵐ v ∂vol6, v ∉ exceptionalSource m b :=
      (source_ae b).mono fun _ hv h₀ => h₀.2.2.1 (hv h₀.1 h₀.2.1)
    have hz := ae_iff.mp hh
    simp only [not_not] at hz
    exact hz
  suffices hd : DifferentiableOn ℝ (emit m b w) (exceptionalSource m b) from
    ae_iff.mpr (by simp only [not_not]; exact
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero vol6 hd h)
  rintro v ⟨hp,hf,_,hd⟩
  have ht : DifferentiableAt ℝ (source b) v :=
    (tangent_deriv (y:=0) hp hf _ _ (by simp)).1
  have hr := hd.comp v ht
  have hq := (direct_diff hp).comp v (differentiableAt_fst (𝕜:=ℝ))
  have he := (differentiableAt_fst (𝕜:=ℝ) (p:=v)).norm ℝ hp
  have hh := (frame_deriv (y:=0) hp (by simp)).1.norm ℝ hf
  have hs := hq.inner ℝ differentiableAt_snd
  have hn := he.smul ((hr.fst.sub_const (T.ctr m 0)).const_smul (T.radius m)⁻¹)
  have hv := hh.smul hr.snd
  exact ((hs.smul ((hn.prodMk hv).sub_const w)).const_add w).differentiableWithinAt

def retained (T : Table) (m : Fin T.k) : Set (X) :=
  {u ∈ Ω | oneTouch T (out T m u)}

theorem avoid_double (m : Fin T.k) (w : X) :
    ∀ᵐ v ∂vol6, ∀ u ∈ Ω, ∀ s : ℝ, ray w s u = v → u ∈ retained T m := by
  filter_upwards [ae_all_iff.mpr fun b => emitted_null m b w] with v h
  intro u hu r hr
  obtain ⟨hx,hm⟩ := out_mem T m hu
  refine ⟨hu,?_⟩
  intro s t b c hs ht hst
  obtain ⟨v',h₁,h₂,h₃,h₄,h₅,h₆⟩ := source_exists hu r b hx.1 hs.2 (orthogonal_touch hx hs)
  have hf : source b v' = flow0 s (out T m u) := h₃
  obtain ⟨he,hd⟩ := before_hit hx hm hs.1.1
  apply h b
  refine ⟨v',⟨h₁,h₂,?_,by rw [hf];exact hd⟩,?_⟩
  · rw [hf]
    exact two_touch hx hs ht hst
  rw [emit,hf,he,pack_out hu h₄ h₅,h₆,hr]
end Flows.Billiards3D.Section.Polygon.Visibility
end
