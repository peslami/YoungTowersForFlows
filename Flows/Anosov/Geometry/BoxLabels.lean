module

public import Flows.Anosov.Geometry.BoxInverse
public import Flows.Anosov.Geometry.BoxRestrict

/-! # Flow boxes from transverse labels -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Labels
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
  {p : M} {f : M → Coordinates}



/-- Transverse labels.
Require nonzero variations of the two labels along the respective strong directions. -/
def Transverse (A : Flow M) (f : M → Coordinates) (p : M) : Prop :=
  (∃ v ∈ A.unstable p, (mfderiv I₃ Iᶜ f p v).1.1 ≠ 0) ∧
    (∃ w ∈ A.stable p, (mfderiv I₃ Iᶜ f p w).1.2 ≠ 0)

/-- Surjectivity of the differential.
Set the two strong components before correcting the height. -/
theorem onto (ha : Along A f p) (ht : Transverse A f p) :
    Function.Surjective (mfderiv I₃ Iᶜ f p) := by
  obtain ⟨⟨v,hv,hx⟩,⟨w,hw,hy⟩⟩ := ht
  let L : TangentSpace I₃ p →L[ℝ] Coordinates := mfderiv I₃ Iᶜ f p
  rintro ⟨⟨x,y⟩,t⟩
  let a := x / (L v).1.1
  let b := y / (L w).1.2
  let c := t - (a * (L v).2 + b * (L w).2)
  refine ⟨a • v + b • w + c • A.X p,?_⟩
  change L _ = _
  have h₀ : L (A.X p) = ((0,0),1) := ha.1.2
  have h₁ : (L v).1.2 = 0 := ha.2.2 v hv
  have h₂ : (L w).1.1 = 0 := ha.2.1 w hw
  rw [map_add,map_add,map_smul,map_smul,map_smul,h₀]
  apply Prod.ext
  · apply Prod.ext
    · simpa [h₂,a] using! div_mul_cancel₀ x hx
    · simpa [h₁,b] using! div_mul_cancel₀ y hy
  · simp [c]

/-- Box with prescribed coordinates.
Invert the three coordinates and restrict the target to a smaller cube. -/
theorem box_exact (h₀ : f p = 0) (ha : ∀ᶠ x in 𝓝 p, Along A f x)
    (ht : Transverse A f p) :
    ∃ d : Chart M, A.Adapted d ∧ p ∈ d.source ∧ d p = 0 ∧ d =ᶠ[𝓝 p] f := by
  let := A.smooth
  have h := ha.self_of_nhds
  obtain ⟨b,hp,hb,hc⟩ := inverse h.1.1 (onto h ht)
  rw [h₀] at hc
  obtain ⟨d,hd,hp',hz,he⟩ := restrict_exact hp (hb.eq_of_nhds.trans h₀) hc
    (A := A) (by
      filter_upwards [ha,eventually_eventually_nhds.mpr hb] with x hx he
      exact hx.congr he)
  exact ⟨d,hd,hp',hz,he.trans hb⟩

/-- Centered adapted box.
Keep the chart and the value at its center. -/
theorem box (h₀ : f p = 0) (ha : ∀ᶠ x in 𝓝 p, Along A f x)
    (ht : Transverse A f p) :
    ∃ d : Chart M, A.Adapted d ∧ p ∈ d.source ∧ d p = 0 := by
  obtain ⟨d,hd,hp',hz',_⟩ := box_exact h₀ ha ht
  exact ⟨d,hd,hp',hz'⟩

end Flows.Anosov.Flow.Labels
