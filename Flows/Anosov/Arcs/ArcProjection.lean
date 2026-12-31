module

public import Flows.Anosov.Arcs.ArcObservable

/-! # Projection of the thickened measure -/

@[expose] public section
open Flows.Framework
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Arcs
open Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M]
    {P : BorelFlow M}

variable {b : Box P} {v δ C E : ℝ} {f w k : ℝ → ℝ}

theorem marginal_support (b : Box P) :
    (∀ᵐ x ∂b.ν, x ∈ b.I) ∧ (∀ᵐ y ∂b.σ, y ∈ b.J) := by
  have h (μ : Measure ℝ) (I : Set ℝ) (hi : IsCompact I) (hμ : μ univ = 1) (h : μ I = 1) :
      ∀ᵐ x ∂μ, x ∈ I := by
    apply ae_iff.mpr
    change μ Iᶜ = 0
    rw [measure_compl hi.measurableSet (h.trans_ne ENNReal.one_ne_top),h,hμ,tsub_self]
  exact ⟨h _ _ b.compact b.mass b.full,
    h _ _ b.stableCompact b.stableMass b.stableFull⟩

namespace Cutoffs
variable (h : Cutoffs b v δ w k C E)
include h

/-- Mass in each height interval. -/
theorem section_mass (x y : ℝ) :
    w y * (∫ s in Ioo (-b.h) b.h, k (shifted b v ((x,y),s))) = w y := by
  by_cases hy : w y = 0
  · simp [hy]
  have hz (s : ℝ) (hs : s ∉ Ioo (-b.h) b.h) : k (shifted b v ((x,y),s)) = 0 := by
    by_contra hk
    exact hs (abs_lt.mp ((h.inside ((x,y),s) hy hk).trans (half_lt_self b.height)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  change w y * (∫ s : ℝ, k (s - (b.D (x,y) - b.D (x,v)))) = w y
  rw [integral_sub_right_eq_self,h.height.mass,mul_one]

end Cutoffs

/-- Bounded measurable tests. -/
def Test (g : M → ℝ) := Measurable g ∧ ∃ K : ℝ, ∀ p, |g p| ≤ K

/-- Local product identity.
Use the density before normalizing the transverse measure. -/
def ProductFormula (b : Box P) (μ : Measure M) : Prop :=
  ∀ g, Test g →
    (∫ x in place b '' parameters b, g x ∂μ) =
      ∫ x, ∫ y, ∫ s in Ioo (-b.h) b.h,
        b.H (x,y) * g (place b ((x,y),s)) ∂volume ∂b.σ ∂b.ν

variable {μ : Measure M}

/-- Cancellation of the transverse density. -/
theorem weighted_integral (b : Box P) (hp : ProductFormula b μ) (v : ℝ) (f w k : ℝ → ℝ)
    (G : M → ℝ) (ht : Test (fun p => spread b (weight b v f w k) p * G p)) :
    (∫ p, spread b (weight b v f w k) p * G p ∂μ) =
      ∫ x, ∫ y, ∫ s in Ioo (-b.h) b.h,
        f x * w y * k (shifted b v ((x,y),s)) * G (place b ((x,y),s)) ∂volume ∂b.σ ∂b.ν := by
  obtain ⟨hx,hy⟩ := marginal_support b
  obtain ⟨_,c,_,hc,_,_,hr⟩ := b.regular
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := place b '' parameters b)
    (fun p hp => by rw [spread_zero b _ hp,zero_mul])]
  refine (hp _ ht).trans ?_
  apply integral_congr_ae
  filter_upwards [hx] with x hi
  apply integral_congr_ae
  filter_upwards [hy] with y hj
  have hH := (hc.trans_le (hr (x,y) ⟨hi,hj⟩)).ne'
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change b.H (x,y) * (spread b (weight b v f w k) (place b ((x,y),s)) * _) = _
  rw [spread_place b _ (show ((x,y),s) ∈ parameters b from ⟨⟨hi,hj⟩,hs⟩)]
  simp only [weight,place]
  field_simp [hH]

/-- Projection with a prescribed horizontal factor.
The measure in the transverse formula is unnormalized. Its density
cancels before the two normalized factors are integrated. -/
theorem Cutoffs.project (h : Cutoffs b v δ w k C E) (hp : ProductFormula b μ) {G : M → ℝ} {g : ℝ → ℝ}
    (ht : Test (fun p => spread b (weight b v f w k) p * G p))
    (hG : ∀ z ∈ parameters b, G (place b z) = g z.1.1) :
    (∫ p, spread b (weight b v f w k) p * G p ∂μ) = ∫ x, f x * g x ∂b.ν := by
  rw [weighted_integral b hp v f w k G ht]
  apply integral_congr_ae
  filter_upwards [(marginal_support b).1] with x hx
  calc
    _ = ∫ y, f x * g x * w y ∂b.σ := by
      apply integral_congr_ae
      filter_upwards [(marginal_support b).2] with y hy
      calc
        _ = ∫ s in Ioo (-b.h) b.h,
            f x * g x * w y * k (shifted b v ((x,y),s)) := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro s hs
          simp only [hG _ (show ((x,y),s) ∈ parameters b from ⟨⟨hx,hy⟩,hs⟩)]
          ring
        _ = _ := by rw [integral_const_mul,mul_assoc (f x * g x),h.section_mass]
    _ = _ := by rw [integral_const_mul,h.vertical.mass,mul_one]

theorem Cutoffs.mass (h : Cutoffs b v δ w k C E) (hp : ProductFormula b μ)
    (ht : Test (spread b (weight b v f w k))) :
    (∫ p, spread b (weight b v f w k) p ∂μ) = ∫ x, f x ∂b.ν := by
  simpa only [mul_one] using h.project hp (f := f) (G := fun _ => 1) (g := fun _ => 1)
    (by simpa only [mul_one] using ht) (fun _ _ => rfl)

end Flows.Anosov.Arcs
