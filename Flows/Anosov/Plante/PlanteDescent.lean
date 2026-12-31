module

public import Flows.Anosov.Plante.PlantePeriods

/-! # Descent of the primitive through the periodic parametrization -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral.Torus
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}

variable {π : E → G.level 0} {B : E → ℝ}

/-- Fundamental square.
Include all sides for compactness. -/
def square := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

/-- Compactness of the square.
Take the product of two compact intervals. -/
theorem compact_square : IsCompact square := isCompact_Icc.prod isCompact_Icc

/-- Representatives in the square.
Remove the integer parts of both coordinates. -/
theorem square_rep (u : E) : ∃ v ∈ square, ∃ z : L, u = v + lattice z := by
  refine ⟨(Int.fract u.1,Int.fract u.2),⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩⟩,(⌊u.1⌋,⌊u.2⌋),?_⟩
  ext <;> simp [lattice,-Int.self_sub_floor,Int.fract]

/-- Continuity of a lifted primitive.
Use local agreement up to a constant with continuous clock readings. -/
theorem lifted_continuous (hp : Param π) (hb : F.Lifted (Subtype.val ∘ π) B) :
    Continuous B := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i,hi⟩ := F.covers (π x).val
  have hc : ContinuousAt (fun y => (F.box i).clock (π y).val) x :=
    ((F.box i).clock_continuous (F.source hi)).comp (f := Subtype.val ∘ π) (continuous_subtype_val.comp hp.continuous).continuousAt
  apply ((hc.sub (continuousAt_const (y := (F.box i).clock (π x).val))).add
    (continuousAt_const (y := B x))).congr
  filter_upwards [hb x i hi] with y hy
  exact (sub_eq_iff_eq_add.mp hy).symm

section
open Model
variable (P : Model π)
include P

/-- Maximum over a fiber.
Reduce to the compact part in the fundamental square. -/
theorem Model.maximum (hb : F.Lifted (Subtype.val ∘ π) B)
    (x : G.level 0) (hx : x ∈ range π) :
    ∃ u ∈ square, π u = x ∧ ∀ v, π v = x → B v ≤ B u := by
  have h : IsCompact (square ∩ π ⁻¹' {x}) :=
    compact_square.inter_right (isClosed_singleton.preimage P.continuous)
  have hn : (square ∩ π ⁻¹' {x}).Nonempty := by
    obtain ⟨y,hy⟩ := hx
    obtain ⟨v,hv,z,rfl⟩ := square_rep y
    exact ⟨v,hv,(P.shift v z).symm.trans hy⟩
  obtain ⟨u,⟨hu,hx⟩,hm⟩ := h.exists_isMaxOn hn (lifted_continuous P.toParam hb).continuousOn
  refine ⟨u,hu,hx,fun v hv => ?_⟩
  obtain ⟨w,hw,z,rfl⟩ := square_rep v
  rw [P.periodic hb]
  exact hm (show w ∈ square ∩ π ⁻¹' {x} from ⟨hw,(P.shift w z).symm.trans hv⟩)

/-- Choice of maximizing values.
Use the maximum on each nonempty fiber. -/
theorem Model.selects (hb : F.Lifted (Subtype.val ∘ π) B) :
    ∃ b : G.level 0 → ℝ, ∀ x ∈ range π, ∃ u ∈ square, π u = x ∧
      b x = B u ∧ ∀ v, π v = x → B v ≤ b x := by
  classical
  choose u h using fun x hx => P.maximum hb x hx
  refine ⟨fun x => if hx : x ∈ range π then B (u x hx) else 0,fun x hx => ?_⟩
  simp only [dite_eq_left hx]
  exact ⟨_,(h x hx).1,(h x hx).2.1,rfl,(h x hx).2.2⟩

/-- Descent by maxima.
Use openness and compactness to recover the local differences. -/
theorem Model.descend (hb : F.Lifted (Subtype.val ∘ π) B) :
    ∃ b : G.level 0 → ℝ, ∀ x ∈ range π, ∀ i, x.val ∈ F.U i → ∀ᶠ y in 𝓝 x,
      b y - b x = (F.box i).clock y.val - (F.box i).clock x.val := by
  obtain ⟨b,hb'⟩ := P.selects hb
  refine ⟨b,fun x hx i hi => ?_⟩
  let f := fun y : G.level 0 => (F.box i).clock y.val
  let S := {u | B u - f (π u) ≤ b x - f x}
  have hE : ∀ u, π u = x → ∀ᶠ v in 𝓝 u,
      B v - f (π v) = B u - f x := by
    intro u hu
    filter_upwards [hb u i (show (π u).val ∈ F.U i by rwa [hu])] with v hv
    change B v - B u = f (π v) - f (π u) at hv
    rw [hu] at hv
    linarith
  obtain ⟨u,_,hu,hbu,hmax⟩ := hb' x hx
  have hmem : x ∉ π '' (square \ interior S) := by
    rintro ⟨v,⟨_,hn⟩,hv⟩
    apply hn
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hE v hv] with w hw
    exact hw.le.trans (sub_le_sub (hmax v hv) le_rfl)
  have hcl := (compact_square.diff (isOpen_interior (s := S))).image P.continuous
  have hU : π '' {v | B v - f (π v) = B u - f x} ∈ 𝓝 x := by
    have hs : {v | B v - f (π v) = B u - f x} ∈ 𝓝 u := hE u hu
    have h := P.opened.image_mem_nhds hs
    rwa [hu] at h
  filter_upwards [hU,hcl.isClosed.isOpen_compl.mem_nhds hmem] with y hy hn
  obtain ⟨w,hw,he⟩ := hy
  obtain ⟨v,hv,hp,he',hmax'⟩ := hb' y ⟨w,he⟩
  have hm : v ∈ interior S := by
    by_contra hh
    exact hn ⟨v,⟨hv,hh⟩,hp⟩
  have h₁ : B v - f (π v) ≤ b x - f x := interior_subset hm
  change B w - f (π w) = B u - f x at hw
  rw [he] at hw
  rw [hp] at h₁
  change b y - b x = f y - f x
  linarith [hmax' w he]

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral.Torus
