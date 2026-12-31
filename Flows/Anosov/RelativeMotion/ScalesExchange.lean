module

public import Flows.Anosov.RelativeMotion.ScalesReverseJacobian
public import Flows.Anosov.Scales.ScalesFlightSides

/-! # Circuit time under exchange of the two coordinates -/

@[expose] public section
open Set Metric Real Manifold Bundle
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b c : Chart M} {U : Box A} {x y z u : ℝ}

/-- Reversed form.
Negate the canonical form under reversal of the generator. -/
theorem negative_form (A : Flow M) (p : M) : A.backward.θ p = -A.θ p := by
  symm
  refine A.backward.θ_unique p _ ?_ (fun v hv => ?_) (fun v hv => ?_)
  · change -(A.θ p (-A.X p)) = 1
    rw [map_neg,neg_neg,A.θ_X]
  · exact neg_eq_zero.mpr (A.θ_zero (Submodule.mem_sup_right hv))
  exact neg_eq_zero.mpr (A.θ_zero (Submodule.mem_sup_left hv))

/-- Pullback after exchange.
Exchange the two components of the tangent vector. -/
theorem swapped_pull (hb : A.Adapted b) (hc : ∀ w, disk c w = disk b w.swap)
    (w v : ℝ × ℝ) (hw : (w.swap,(0:ℝ)) ∈ b.target) :
    A.backward.pull c w v = -A.pull b w.swap v.swap := by
  have hs := (hasFDerivAt_id (𝕜 := ℝ) w).snd.prodMk (hasFDerivAt_id (𝕜 := ℝ) w).fst
  have h₀ := (hasFDerivAt_id (𝕜 := ℝ) w.swap).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) w.swap)
  have hd : MDifferentiableAt I₂ I₃ (disk b) w.swap :=
    (hb.back hw).comp w.swap (mdifferentiableAt_iff_differentiableAt.mpr h₀.differentiableAt)
  have he := mfderiv_comp_apply w hd
    (mdifferentiableAt_iff_differentiableAt.mpr hs.differentiableAt) v
  erw [mfderiv_eq_fderiv,hs.fderiv] at he
  have hc' : disk c = disk b ∘ Prod.swap := funext hc
  unfold pull
  rw [hc']
  change A.backward.θ (disk b w.swap) (mfderiv I₂ I₃ (disk b ∘ Prod.swap) w v) = _
  rw [negative_form,he]
  rfl

/-- Horizontal component.
Read the old vertical component with reversed sign. -/
theorem swapped_horizontal (hc : ∀ w, disk c w = disk U.b w.swap)
    (hx : x ∈ labels U) (hy : y ∈ labels U) (hu : u ∈ labels U) :
    (∫ t in y..u, (A.backward.coefficients c).P t x) =
      -(∫ t in y..u, (A.coefficients U.b).Q x t) := by
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  have ho : OrdConnected (labels U) := convex_iff_ordConnected.mp (convex_closedBall _ _)
  have hz : (x,t) ∈ full U := ⟨hx,ho.uIcc_subset hy hu ht⟩
  exact swapped_pull U.adapted hc (t,x) (1,0) (U.outer (full_outer hz))

/-- Vertical component.
Read the old horizontal component with reversed sign. -/
theorem swapped_vertical (hc : ∀ w, disk c w = disk U.b w.swap)
    (hx : x ∈ labels U) (hz : z ∈ labels U) (hy : y ∈ labels U) :
    (∫ t in x..z, (A.backward.coefficients c).Q y t) =
      -(∫ t in x..z, (A.coefficients U.b).P t y) := by
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  have ho : OrdConnected (labels U) := convex_iff_ordConnected.mp (convex_closedBall _ _)
  have hw : (t,y) ∈ full U := ⟨ho.uIcc_subset hx hz ht,hy⟩
  exact swapped_pull U.adapted hc (y,t) (0,1) (U.outer (full_outer hw))

/-- Circuit after exchange.
Account for both the reversed form and orientation. -/
theorem swapped_time (hc : ∀ w, disk c w = disk U.b w.swap)
    (hx : x ∈ labels U) (hz : z ∈ labels U) (hy : y ∈ labels U) (hu : u ∈ labels U) :
    (A.backward.coefficients c).time y u x z = (A.coefficients U.b).time x z y u := by
  unfold Circulation.Form.time
  rw [swapped_horizontal hc hx hy hu,swapped_horizontal hc hz hy hu,
    swapped_vertical hc hx hz hy,swapped_vertical hc hx hz hu]
  ring

/-- Circuit transport.
Express the transported circuit in reversed coordinates. -/
theorem Band.swap_transport {P : Parameters A} {n : ℕ} {l : ℝ} (Q : Band P n l)
    (hc : ∀ w, disk c w = disk (Q.S.W n).b w.swap)
    (hx : x ∈ Icc Q.a Q.b) (hz : z ∈ Icc Q.a Q.b)
    (hy : y ∈ Icc Q.c Q.d) (hu : u ∈ Icc Q.c Q.d) :
    (A.backward.coefficients c).time (coord Q.S.g n y) (coord Q.S.g n u)
      (coord Q.S.f n x) (coord Q.S.f n z) = (A.coefficients Q.U.b).time x z y u := by
  have h₁ := full_coord Q.track le_rfl (Q.first.ge hx) (Q.second hy)
  have h₂ := full_coord Q.track le_rfl (Q.first.ge hz) (Q.second hu)
  rw [Q.transport_time hx hz hy hu]
  exact swapped_time hc h₁.1 h₂.1 h₁.2 h₂.2

end Flows.Anosov.Scales
