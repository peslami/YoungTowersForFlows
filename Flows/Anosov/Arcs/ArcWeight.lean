module

public import Flows.Anosov.Arcs.ArcStableFactors
public import Flows.Anosov.Arcs.ArcLocalBounds

/-! # Uniform Hölder bounds for the shifted test -/

@[expose] public section
open Flows.Framework
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Arcs
open Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M]
    {P : BorelFlow M}

variable {γ α β F K C E : ℝ}

/-- Shifted height and transverse test. -/
def shifted (b : Box P) (v : ℝ) (z : Coordinates) :=
  z.2 - (b.D z.1 - b.D (z.1.1,v))

def weight (b : Box P) (v : ℝ) (f w k : ℝ → ℝ) (z : Coordinates) :=
  f z.1.1 * w z.1.2 * k (shifted b v z) * (b.H z.1)⁻¹

theorem horizontal_bound (b : Box P) {f : ℝ → ℝ}
    (hf : HolderControl (fun x : b.I => f x) γ F) (hβ : β ∈ Ioc (0 : ℝ) 1) (h : β ≤ γ) :
    Bound (parameters b) β F (fun z => f z.1.1) := by
  have hF := hf.nonneg
  refine ⟨hF,fun z hz => by simpa using hf.bound ⟨z.1.1,hz.1.1⟩,?_⟩
  intro x hx y hy hd
  have h' := hf.variation ⟨x.1.1,hx.1.1⟩ ⟨y.1.1,hy.1.1⟩
  rw [Real.norm_eq_abs] at h'
  have h₁ : dist x.1.1 y.1.1 ≤ dist x y :=
    (le_max_left _ _).trans (le_max_left _ _)
  have h₂ := Real.rpow_le_rpow dist_nonneg h₁ (hβ.1.le.trans h)
  have h₃ := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd hβ.1.le h
  exact h'.trans (mul_le_mul_of_nonneg_left (h₂.trans h₃) hF)

theorem height_bound (b : Box P) (v : ℝ) {k : ℝ → ℝ} (hk : Factor volume k E)
    (hd : HolderControl b.D α K) (hβ : β ∈ Ioc (0 : ℝ) 1) (h : β ≤ α) :
    Bound (parameters b) β (E*(1+2*K)) (fun z => k (shifted b v z)) := by
  have hK := hd.nonneg
  have he := (hk.nonneg 0).trans (hk.size _)
  refine ⟨by positivity,?_,?_⟩
  · intro z _
    rw [abs_of_nonneg (hk.nonneg _)]
    exact (hk.size _).trans (le_mul_of_one_le_right he (by linarith))
  intro x hx y hy hu
  have hi : Bound (parameters b) β K (b.D ∘ Prod.fst) :=
    Bound.pull hd hβ.1 h _ (fun _ _ _ _ => le_max_left _ _)
  have hj : Bound (parameters b) β K (fun z => b.D (z.1.1,v)) := by
    refine Bound.pull hd hβ.1 h (fun z : Coordinates => (z.1.1,v)) ?_
    intro z _ w _
    rw [dist_prod_same_right]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hh : |x.2-y.2| ≤ dist x y ^ β := by
    rw [← Real.dist_eq]
    exact (show dist x.2 y.2 ≤ dist x y from le_max_right _ _).trans
      (Real.self_le_rpow_of_le_one dist_nonneg hu hβ.2)
  refine (hk.lip _ _).trans ?_
  rw [mul_assoc,Real.dist_eq]
  refine mul_le_mul_of_nonneg_left ?_ he
  rw [show shifted b v x - shifted b v y =
    (x.2-y.2) - (b.D x.1-b.D y.1) + (b.D (x.1.1,v)-b.D (y.1.1,v)) by unfold shifted; ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_sub _ _).trans (add_le_add hh (hi.local_bound x hx y hy hu)))
    (hj.local_bound x hx y hy hu)).trans
  exact le_of_eq (by ring)

theorem vertical_bound (b : Box P) {w : ℝ → ℝ} (hw : Factor b.σ w C) (hβ : β ∈ Ioc (0 : ℝ) 1) :
    Bound (parameters b) β C (fun z => w z.1.2) := by
  have hc := (hw.nonneg 0).trans (hw.size _)
  refine ⟨hc,fun z _ => (abs_of_nonneg (hw.nonneg _)).le.trans (hw.size _),?_⟩
  intro x _ y _ hd
  have h : dist x.1.2 y.1.2 ≤ dist x y := (le_max_right _ _).trans (le_max_left _ _)
  exact (hw.lip _ _).trans (mul_le_mul_of_nonneg_left
    (h.trans (Real.self_le_rpow_of_le_one dist_nonneg hd hβ.2)) hc)

/-- Uniform estimate in coordinates.
The first and third factors may vary in size. Their bounds enter linearly. -/
theorem weight_bound (b : Box P) (hγ : γ ∈ Ioc (0 : ℝ) 1) (hc : 0 < C) :
    ∃ β L : ℝ, β ∈ Ioc (0 : ℝ) 1 ∧ 0 < L ∧ ∀ v f w k F E,
      HolderControl (fun x : b.I => f (x:ℝ)) γ F → Factor b.σ w C → Factor volume k E →
      Bound (parameters b) β (L*E*F) (weight b v f w k) := by
  obtain ⟨K,c,α,hc',ha,hH,hh⟩ := b.regular
  obtain ⟨J,η,_,hj,hη,_,hd,_⟩ := b.shifts
  have hK := hH.nonneg
  let β := min γ (min α η)
  have hβ : β ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min hγ.1 (lt_min ha.1 hη.1),(min_le_left _ _).trans hγ.2⟩
  have h : β ≤ min α η := min_le_right _ _
  let L := 8*C*(1+2*J)*(c⁻¹+K/(c*c))
  refine ⟨β,L,hβ,by unfold L; positivity,?_⟩
  intro v f w k F E hf hw hk
  have h₁ := horizontal_bound b hf hβ (min_le_left _ _)
  have h₂ := vertical_bound b hw hβ
  have h₃ := height_bound b v hk hd hβ (h.trans (min_le_right _ _))
  have h₄ : Bound (parameters b) β K (b.H ∘ Prod.fst) :=
    Bound.pull hH hβ.1 (h.trans (min_le_left _ _)) _ (fun _ _ _ _ => le_max_left _ _)
  have h₅ := h₄.reciprocal hc' (fun z hz => hh z.1 hz.1)
  rw [show L*E*F = 2*(2*(2*F*C)*(E*(1+2*J)))*(c⁻¹+K/(c*c)) by unfold L; ring]
  exact ((h₁.mul h₂).mul h₃).mul h₅

end Flows.Anosov.Arcs
