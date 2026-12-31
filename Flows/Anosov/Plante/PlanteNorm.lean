module

public import Flows.Anosov.Plante.PlanteDiagonal

/-! # Length of the lift to the strong plane -/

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

/-- Length of a horizontal vector.
Use its unique representative in the strong plane. -/
def length (A : Flow M) (b : Chart M) (p : M) (v : ℝ × ℝ) :=
  A.len (b.symm (b p)) (mfderiv Iᶜ I₃ b.symm (b p)
    (v,-(A.coefficients b).linear (b p).1 v))

/-- Length formula.
Evaluate the length using an arbitrary representative in the strong plane. -/
theorem length_of (hb : A.Adapted b) (hp : p ∈ b.source)
    {w : TangentSpace I₃ p} (hw : A.θ p w = 0) :
    length A b p (chartVector b p w).1 = A.len p w := by
  have he := (hb.coordinates hp w).symm.trans hw
  have hs : -(A.coefficients b).linear (b p).1 (chartVector b p w).1 =
      (chartVector b p w).2 := (eq_neg_of_add_eq_zero_right he).symm
  rw [length,hs,Prod.mk.eta]
  have hc {x y : M} (h : x = y) (v : TangentSpace I₃ x) :
      A.len x v = A.len y (tangentSpaceCast I₃ x y v) := by subst y; rfl
  rw [hc (b.left_inv hp)]
  exact congrArg (A.len p) (hb.left hp w)

/-- Positive definiteness.
A nonzero horizontal coordinate gives a nonzero representative. -/
theorem length_pos (hb : A.Adapted b) (hp : p ∈ b.source) {v : ℝ × ℝ} (hv : v ≠ 0) :
    0 < length A b p v := by
  apply A.len_pos
  intro h
  have he := hb.right (b.map_source hp) (v,-(A.coefficients b).linear (b p).1 v)
  rw [h,map_zero] at he
  exact hv (congrArg Prod.fst he.symm)

/-- Homogeneity.
Use linearity of the lift and homogeneity of Riemannian length. -/
theorem length_smul (A : Flow M) (b : Chart M) (p : M) (r : ℝ) (v : ℝ × ℝ) :
    length A b p (r • v) = |r| * length A b p v := by
  have he : (r • v,-(A.coefficients b).linear (b p).1 (r • v)) =
      r • ((v,-(A.coefficients b).linear (b p).1 v) : Coordinates) := by
    ext <;> simp
  rw [length,he,length,← A.len_smul]
  exact congrArg (A.len _) (map_smul (mfderiv Iᶜ I₃ b.symm (b p)) r
    (show TangentSpace Iᶜ (b p) from (v,-(A.coefficients b).linear (b p).1 v)))

/-- Continuity of the length.
Lift a fixed horizontal vector continuously in the base point. -/
theorem length_continuous (hb : A.Adapted b) (hp : p ∈ b.source) (v : ℝ × ℝ) :
    ContinuousAt (fun q => length A b q v) p := by
  let := A.smooth
  let W := fun q => (v,-(A.coefficients b).linear (b q).1 v)
  let V := fun q => (⟨b q,W q⟩ : TangentBundle Iᶜ Coordinates)
  have h : ContinuousAt W p :=
    continuousAt_const.prodMk (((hb.continuous_P hp).mul continuousAt_const).add
      ((hb.continuous_Q hp).mul continuousAt_const)).neg
  have hT : Continuous (fun z : Coordinates × Coordinates =>
      (⟨z.1,z.2⟩ : TangentBundle Iᶜ Coordinates)) :=
    (tangentBundleModelSpaceHomeomorph Iᶜ).symm.continuous
  have hV : ContinuousAt V p :=
    hT.continuousAt.comp
      (f := fun q => (b q,W q)) ((b.continuousAt hp).prodMk h)
  have ht : ContinuousAt (tangentMap Iᶜ I₃ b.symm) (V p) :=
    (hb.2.2.1.contMDiffAt (b.open_target.mem_nhds (b.map_source hp))).continuousAt_tangentMap
      (by decide)
  apply A.len_continuous
  exact ht.comp (f := V) hV

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
