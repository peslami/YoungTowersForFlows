module

public import Flows.Anosov.Geometry.ActionRegular

/-! # The projected line as a continuous slope field -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Normal
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {p : M} {u w : TangentSpace I₃ p} {b d : Chart M} {a c t : ℝ}
    {L K : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}

/-- Slope field.
Read the slope of a nonzero representative on the chosen line. -/
def field (A : Flow M) (L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x))
    (b : Chart M) (p : M) :=
  read A b p (Classical.epsilon fun v => v ∈ L p ∧ v ≠ 0)

/-- Coordinate slope field.
Express the field as a function on the target of the chart. -/
def value (A : Flow M) (L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x))
    (b : Chart M) (y : Coordinates) :=
  field A L b (b.symm y)

/-- Slope on a span.
A nonzero scalar factor cancels from the ratio. -/
theorem read_span (hu : u ≠ 0) (h : u ∈ Submodule.span ℝ {w}) :
    read A b p u = read A b p w := by
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp h
  have ht : t ≠ 0 := fun e => hu (by rw [e,zero_smul])
  simp only [read,map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    mul_div_mul_left _ _ ht]

/-- Independence of the representative.
Compute the chosen slope on any nonzero vector of the line. -/
theorem field_eq (hL : letI := A.smooth; LineField L) (hu : u ∈ L p) (hn : u ≠ 0) :
    field A L b p = read A b p u := by
  let := A.smooth
  obtain ⟨U,v,_,hp,_,hv⟩ := hL p
  have hl := (hv p hp).2
  have h := Classical.epsilon_spec (show ∃ w, w ∈ L p ∧ w ≠ 0 from ⟨u,hu,hn⟩)
  exact (read_span h.2 (hl ▸ h.1)).trans (read_span hn (hl ▸ hu)).symm

/-- Slope at a strong axis.
Use the ratio formula with invariant slope zero. -/
theorem field_ratio (hL : letI := A.smooth; LineField L)
    (hu : u ∈ L p) (hn : A.len p u = 1) (w : TangentSpace I₃ p) :
    field A L b p = ratio (plane A b p u) (plane A b p w) 0 := by
  rw [field_eq hL hu (unit_ne hn)]
  simp only [read,ratio,zero_mul,add_zero]

/-- Continuity of the slope field.
Use alignment to bound the denominator away from zero locally. -/
theorem field_continuous (hb : Smooth b) (hp : Aligned A b L K p)
    (hL : letI := A.smooth; LineField L) :
    ContinuousAt (field A L b) p := by
  let := A.smooth
  obtain ⟨U,v,ho,hp',hc,hv⟩ := hL p
  have he := hv p hp'
  have h₀ : v p ∈ L p := by rw [he.2]; exact Submodule.subset_span (by simp)
  have hl := A.len_pos p he.1
  have hm : A.len p ((A.len p (v p))⁻¹ • v p) = 1 := by
    rw [A.len_smul,abs_of_pos (inv_pos.mpr hl),inv_mul_cancel₀ hl.ne']
  have hf := (hp.2.2.1 _ ((L p).smul_mem _ h₀) hm).1
  have h₁ : (plane A b p (v p)).1 ≠ 0 := by
    intro h
    simp [map_smul,h] at hf
    norm_num at hf
  have h₂ := hb.plane_continuous hp.1 hp.2.1 (hc.continuousAt (ho.mem_nhds hp'))
  apply (h₂.snd.div h₂.fst h₁).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hp'] with y hy
  have h₃ : v y ∈ L y := by rw [(hv y hy).2]; exact Submodule.subset_span (by simp)
  exact field_eq hL h₃ (hv y hy).1

end Flows.Anosov.Flow.Normal
