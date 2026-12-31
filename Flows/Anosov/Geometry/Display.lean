module

public import Flows.Anosov.Geometry.Frame

/-! # Uniform alignment of smooth frames near their centers -/

@[expose] public section
open Manifold Bundle Set Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Normal
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {p : M} {u w : TangentSpace I₃ p} {b : Chart M}
    {L K : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}

/-- Continuity in coordinates.
Apply the tangent map to a continuous local section. -/
theorem Smooth.coords_continuous {v : ∀ x : M, TangentSpace I₃ x}
    (hb : Smooth b) (hp : p ∈ b.source)
    (hv : letI := A.smooth; ContinuousAt (fun x => (⟨x,v x⟩ : TangentBundle I₃ M)) p) :
    ContinuousAt (fun x => (coords b x (v x) : Coordinates)) p := by
  let := A.smooth
  let V := fun x => (⟨x,v x⟩ : TangentBundle I₃ M)
  have ht : ContinuousAt (tangentMap I₃ Iᶜ b) (V p) :=
    (hb.1.contMDiffAt (b.open_source.mem_nhds hp)).continuousAt_tangentMap (by decide)
  have h : Continuous (fun z : TangentBundle Iᶜ Coordinates => (z.2 : Coordinates)) :=
    (tangentBundleModelSpaceHomeomorph (I := Iᶜ)).continuous.snd
  exact h.continuousAt.comp (ht.comp hv)

/-- Continuity after projection.
Use the nonzero vertical component of the generator. -/
theorem Smooth.plane_continuous {v : ∀ x : M, TangentSpace I₃ x}
    (hb : Smooth b) (hp : p ∈ b.source) (hX : (coords b p (A.X p)).2 ≠ 0)
    (hv : letI := A.smooth; ContinuousAt (fun x => (⟨x,v x⟩ : TangentBundle I₃ M)) p) :
    ContinuousAt (fun x => plane A b x (v x)) p := by
  let := A.smooth
  have h₁ := hb.coords_continuous (A := A) hp hv
  have h₂ := hb.coords_continuous (A := A) hp (A.generator p).continuousAt
  exact h₁.fst.sub ((h₁.snd.div h₂.snd hX).smul h₂.fst)

/-- Normalized components.
Read absolute transverse coordinates per unit of tangent length. -/
def display (A : Flow M) (b : Chart M) (p : M) (u : TangentSpace I₃ p) : ℝ × ℝ :=
  (|(plane A b p u).1| / A.len p u, |(plane A b p u).2| / A.len p u)

/-- Independence of scale.
A nonzero multiple gives the same two normalized components. -/
theorem display_eq (hu : u ≠ 0) (h : u ∈ Submodule.span ℝ {w}) :
    display A b p u = display A b p w := by
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp h
  have ht : t ≠ 0 := fun e => hu (by rw [e,zero_smul])
  simp only [display,map_smul,A.len_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,
    mul_div_mul_left _ _ (abs_ne_zero.mpr ht)]

/-- Continuity of normalized components.
Divide by the positive length of the section at the base point. -/
theorem Smooth.display_continuous {v : ∀ x : M, TangentSpace I₃ x}
    (hb : Smooth b) (hp : p ∈ b.source) (hX : (coords b p (A.X p)).2 ≠ 0)
    (hv : letI := A.smooth; ContinuousAt (fun x => (⟨x,v x⟩ : TangentBundle I₃ M)) p)
    (hn : v p ≠ 0) :
    ContinuousAt (fun x => display A b x (v x)) p := by
  have h := hb.plane_continuous hp hX hv
  have hc := A.len_continuous hv
  have h₀ := (A.len_pos _ hn).ne'
  exact (h.fst.abs.div hc h₀).prodMk (h.snd.abs.div hc h₀)

/-- Nonvanishing of a unit vector.
The zero vector has length zero. -/
theorem unit_ne (hu : A.len p u = 1) : u ≠ 0 := by
  let := A.metric
  intro e
  simp [e,len] at hu

/-- Persistence on unit vectors.
Check an open condition along one local section before changing scale. -/
theorem Smooth.near {P : ℝ × ℝ → Prop} (hb : Smooth b) (hp : p ∈ b.source)
    (hX : (coords b p (A.X p)).2 ≠ 0) (hL : letI := A.smooth; LineField L)
    (hu : u ∈ L p) (hn : A.len p u = 1) (h : ∀ᶠ z in 𝓝 (display A b p u), P z) :
    ∀ᶠ x in 𝓝 p, ∀ v ∈ L x, A.len x v = 1 → P (display A b x v) := by
  let := A.smooth
  obtain ⟨U,v,ho,hp',hc,hv⟩ := hL p
  have he := hv p hp'
  rw [display_eq (unit_ne hn) (he.2 ▸ hu)] at h
  have hf := hb.display_continuous hp hX (hc.continuousAt (ho.mem_nhds hp')) he.1
  filter_upwards [ho.mem_nhds hp',hf.eventually h] with x hx h' w hw hw'
  rwa [display_eq (unit_ne hw') ((hv x hx).2 ▸ hw)]

/-- Alignment of two strong lines.
Require uniform bounds on both projected axes throughout the chart region. -/
def Aligned (A : Flow M) (b : Chart M)
    (L K : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)) (x : M) : Prop :=
  x ∈ b.source ∧ (coords b x (A.X x)).2 ≠ 0 ∧
  (∀ v ∈ L x, A.len x v = 1 → 3/4 < |(plane A b x v).1| ∧
    |(plane A b x v).1| < 5/4 ∧ |(plane A b x v).2| < 1/4) ∧
  (∀ v ∈ K x, A.len x v = 1 → 3/4 < |(plane A b x v).2| ∧
    |(plane A b x v).2| < 5/4 ∧ |(plane A b x v).1| < 1/4)

/-- Persistence of alignment.
Apply the two open conditions to the prescribed axes at the center. -/
theorem aligned_near (hb : Smooth b) (hp : p ∈ b.source)
    (hL : letI := A.smooth; LineField L) (hK : letI := A.smooth; LineField K)
    (hu : u ∈ L p) (hn : A.len p u = 1) (hw : w ∈ K p) (hm : A.len p w = 1)
    (h₀ : coords b p u = first) (h₁ : coords b p w = second)
    (h₂ : coords b p (A.X p) = vertical) :
    ∀ᶠ x in 𝓝 p, Aligned A b L K x := by
  let := A.smooth
  have hX : (coords b p (A.X p)).2 ≠ 0 := by rw [h₂]; exact one_ne_zero
  have h := hb.coords_continuous (A := A) hp (A.generator p).continuousAt
  have h₃ : ∀ᶠ z in 𝓝 (display A b p u), 3/4 < z.1 ∧ z.1 < 5/4 ∧ z.2 < 1/4 := by
    have e : display A b p u = (1,0) := by simp [display,plane_apply,h₀,h₂,hn,first,vertical]
    rw [e]
    have ho : IsOpen {z : ℝ × ℝ | 3/4 < z.fst ∧ z.fst < 5/4 ∧ z.snd < 1/4} :=
      (isOpen_lt (continuous_const (y := (3/4:ℝ)) (X := ℝ × ℝ)) continuous_fst).inter
        ((isOpen_lt continuous_fst (continuous_const (y := (5/4:ℝ)) (X := ℝ × ℝ))).inter
          (isOpen_lt continuous_snd (continuous_const (y := (1/4:ℝ)) (X := ℝ × ℝ))))
    exact ho.mem_nhds (by norm_num)
  have h₄ : ∀ᶠ z in 𝓝 (display A b p w), 3/4 < z.2 ∧ z.2 < 5/4 ∧ z.1 < 1/4 := by
    have e : display A b p w = (0,1) := by simp [display,plane_apply,h₁,h₂,hm,second,vertical]
    rw [e]
    have ho : IsOpen {z : ℝ × ℝ | 3/4 < z.snd ∧ z.snd < 5/4 ∧ z.fst < 1/4} :=
      (isOpen_lt (continuous_const (y := (3/4:ℝ)) (X := ℝ × ℝ)) continuous_snd).inter
        ((isOpen_lt continuous_snd (continuous_const (y := (5/4:ℝ)) (X := ℝ × ℝ))).inter
          (isOpen_lt continuous_fst (continuous_const (y := (1/4:ℝ)) (X := ℝ × ℝ))))
    exact ho.mem_nhds (by norm_num)
  filter_upwards [b.open_source.mem_nhds hp,h.snd.eventually_ne hX,
    hb.near hp hX hL hu hn h₃,hb.near hp hX hK hw hm h₄] with x hx hv hf hg
  refine ⟨hx,hv,fun v h₅ h₆ => ?_,fun v h₅ h₆ => ?_⟩
  · simpa [display,h₆] using hf v h₅ h₆
  · simpa [display,h₆] using hg v h₅ h₆

/-- Existence of aligned frames.
Construct a smooth frame in either order of the strong axes. -/
theorem cover (A : Flow M) (p : M) :
    (∃ b : Chart M, Smooth b ∧ ∀ᶠ x in 𝓝 p, Aligned A b A.unstable A.stable x) ∧
    (∃ b : Chart M, Smooth b ∧ ∀ᶠ x in 𝓝 p, Aligned A b A.stable A.unstable x) := by
  obtain ⟨u,w,h⟩ := A.axes_exists p
  constructor
  · obtain ⟨b,hp,hb,h₁,h₂,h₃⟩ := frame (Or.inl h)
    exact ⟨b,hb,aligned_near hb hp A.unstable_line A.stable_line h.1 h.2.1 h.2.2.1 h.2.2.2 h₁ h₂ h₃⟩
  · obtain ⟨b,hp,hb,h₁,h₂,h₃⟩ := frame (Or.inr h)
    exact ⟨b,hb,aligned_near hb hp A.stable_line A.unstable_line h.2.2.1 h.2.2.2 h.1 h.2.1 h₁ h₂ h₃⟩

end Flows.Anosov.Flow.Normal
