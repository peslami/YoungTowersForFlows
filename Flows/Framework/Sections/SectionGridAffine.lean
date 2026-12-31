module

public import Flows.Framework.Sections.SectionGrid

/-! # Affine volume bounds and local coordinates -/

@[expose] public section
open Flows.Framework.SectionCube (Tests)
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionGrid

variable {d : ℕ} {u p : Fin d → ℝ} {s b : ℝ} {x y : EuclideanSpace ℝ (Fin d)}

/-- The middle half and the doubled testing cube. -/
def middle (u : Fin d → ℝ) (b : ℝ) := cell (fun j => u j+b/4) (b/2)
/-- Doubled testing cube. -/
def doubleCell (u : Fin d → ℝ) (b : ℝ) := cell (fun j => u j-b/2) (2*b)

/-- Changing the coordinate by at most one quarter of the side. -/
theorem middle_transfer (hx : x ∈ middle p s) (h : dist x y ≤ s/4) : y ∈ cell p s := by
  intro i
  have hh := (PiLp.dist_apply_le x y i).trans h
  rw [Real.dist_eq,abs_le] at hh
  obtain ⟨ha,hb⟩ := hx i
  exact ⟨by linarith,by linarith⟩

/-- Transfer to the doubled cube. -/
theorem double_transfer (hx : x ∈ cell p s) (h : dist x y ≤ s/4) : y ∈ doubleCell p s := by
  intro i
  have hh := (PiLp.dist_apply_le x y i).trans h
  rw [Real.dist_eq,abs_le] at hh
  obtain ⟨ha,hb⟩ := hx i
  exact ⟨by linarith,by linarith⟩

/-- Nested testing cubes and their doubles. -/
theorem double_subset (hd : 0 < d) (h : ∀ j, u j ≤ p j ∧ p j+s ≤ u j+b) :
    doubleCell p s ⊆ doubleCell u b := by
  obtain ⟨hl,hr⟩ := h ⟨0,hd⟩
  apply nested_cells
  intro i
  exact ⟨by linarith only [hl,hr,(h i).1],by linarith only [hl,hr,(h i).2]⟩

/-- Chart constants for the lower and upper volume bounds.
Here L bounds the section density and K bounds the local change of coordinates. -/
def massLower (d : ℕ) (L K : ℝ) := (L*K^(2*d)*2^(2*d)*2)⁻¹
/-- Upper volume coefficient. -/
def massUpper (d : ℕ) (L K : ℝ) := L*K^(2*d)*2^(2*d)
/-- Allowed exceptional area. -/
def allowance (d : ℕ) (L K : ℝ) := massLower d L K / (200*d)^d

/-- A single admissible loss for every testing side.
One side of the product is kept at the full width. -/
theorem loss_at_test {L K δ t : ℝ} (hd : 0 < d) (hL : 0 < L) (hK : 0 < K)
    (hδ : 0 < δ) (hb : 0 ≤ b) (hs : δ/(200*d) ≤ s) (ht : δ/(200*d) ≤ t)
    (he : s = b ∨ t = b) :
    allowance d L K * (δ^d*b^d) ≤ massLower d L K * (s^d*t^d) := by
  have hp : 0 < massLower d L K := by unfold massLower; positivity
  rw [allowance,div_mul_eq_mul_div,mul_div_assoc, mul_div_right_comm,← div_pow]
  rcases he with rfl|rfl
  · rw [mul_comm ((δ/(200*d))^d)]
    gcongr
  gcongr

/-- From raw volumes to absolute tile estimates.
The lower estimate pays for removing the exceptional points in the cube. -/
theorem raw_product {L K δ t m a : ℝ} (hd : 0 < d) (hL : 0 < L) (hK : 0 < K)
    (hδ : 0 < δ) (hb : 0 ≤ b) (hs : δ/(200*d) ≤ s) (ht : δ/(200*d) ≤ t)
    (he : s = b ∨ t = b)
    (ha : a ≤ allowance d L K * (δ^d*b^d))
    (hl : L⁻¹ * ((K^(2*d))⁻¹ * ((s/2)^d*(t/2)^d)) ≤ m + a)
    (hu : m ≤ L * (K^(2*d) * ((2*s)^d*(2*t)^d))) :
    m ∈ Icc (massLower d L K * (s^d*t^d)) (massUpper d L K * (s^d*t^d)) := by
  have h := ha.trans (loss_at_test hd hL hK hδ hb hs ht he)
  have h₂ : L⁻¹ * ((K^(2*d))⁻¹ * ((s/2)^d*(t/2)^d)) =
      2 * (massLower d L K * (s^d*t^d)) := by
    unfold massLower
    rw [two_mul,pow_add,pow_add,div_pow,div_pow]
    field_simp
  refine ⟨by linarith only [h,hl,h₂],hu.trans_eq ?_⟩
  unfold massUpper
  rw [two_mul,pow_add,pow_add,mul_pow,mul_pow]
  ring

end Flows.Framework.SectionGrid
end

open Set MeasureTheory Metric Module
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionGrid

variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M} {d : ℕ} {K : ℝ} {L : ℝ}

/-- Volume distortion of a linear change in 2d coordinates.
Comparison on the unit ball suffices by invariance of Haar measure. -/
theorem linear_upper (f : Space d ≃ₗ[ℝ] Space d) (hk : 0 < K)
    (hb : ∀ x, ‖x‖ ≤ K * ‖f x‖) (s : Set (Space d)) :
    volume (f ⁻¹' s) ≤ ENNReal.ofReal (K ^ (2*d)) * volume s := by
  have : (volume : Measure (Space d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h : f ⁻¹' ball 0 1 ⊆ ball 0 K := by
    intro x hx
    rw [mem_preimage,mem_ball,dist_zero_right] at hx
    rw [mem_ball,dist_zero_right]
    exact (hb x).trans_lt ((mul_lt_mul_of_pos_left hx hk).trans_eq (mul_one K))
  have ht := measure_mono (μ := volume) h
  rw [Measure.addHaar_preimage_linearEquiv,Measure.addHaar_ball_of_pos _ _ hk,
    show finrank ℝ (Space d) = 2*d by simp [Space,Axis,two_mul]] at ht
  rw [Measure.addHaar_preimage_linearEquiv]
  have hd := (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne'
    measure_ball_lt_top.ne).mp ht
  exact mul_le_mul_left hd _

/-- The affine adjustment in both directions. -/
theorem Affine.volume_bounds (f : Affine d K) (hk : 0 < K) (s : Set (Space d)) :
    volume (f.coord ⁻¹' s) ≤ ENNReal.ofReal (K^(2*d)) * volume s ∧
      volume s ≤ ENNReal.ofReal (K^(2*d)) * volume (f.coord ⁻¹' s) := by
  have : (volume : Measure (Space d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have he : volume (f.coord ⁻¹' s) = volume (f.linear ⁻¹' s) := by
    have h := measure_preimage_add_right (volume : Measure (Space d)) (-f.origin)
      (f.linear ⁻¹' s)
    simpa only [coord,sub_eq_add_neg,preimage_preimage] using! h
  rw [he]
  refine ⟨linear_upper f.linear hk f.lower s,?_⟩
  have hb (x : Space d) : ‖x‖ ≤ K * ‖f.linear.symm x‖ := by
    simpa only [LinearEquiv.apply_symm_apply] using f.upper (f.linear.symm x)
  have ht := linear_upper f.linear.symm hk hb (f.linear ⁻¹' s)
  rwa [show f.linear.symm ⁻¹' (f.linear ⁻¹' s) = s by ext x; simp] at ht

/-- Section points in a prescribed chart set. -/
def CoordinatesMap.onSection (U : CoordinatesMap d S K) (s : Set (Space d)) :=
  (U.domain ∩ carrier S) ∩ U.coord ⁻¹' s

/-- The measure of a product in affine coordinates.
Both sides use the original section measure. -/
theorem CoordinatesMap.Density.affine {U : CoordinatesMap d S K} (h : U.Density L)
    (hk : 0 < K) (hl : 0 < L) (f : Affine d K) (u v : Fin d → ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hi : f.coord ⁻¹' (cell u s ×ˢ cell v t) ⊆ U.target) :
    (area S).real (U.onSection (f.coord ⁻¹' (cell u s ×ˢ cell v t))) ∈
      Icc (L⁻¹ * ((K^(2*d))⁻¹ * (s^d*t^d))) (L * (K^(2*d) * (s^d*t^d))) := by
  have hc : Continuous f.coord :=
    f.linear.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)
  obtain ⟨h₁,h₂⟩ := h _ hi
    (((cell_borel u s).prod (cell_borel v t)).preimage hc.measurable)
  obtain ⟨hu,hv⟩ := f.volume_bounds hk (cell u s ×ˢ cell v t)
  have hf : volume (cell u s ×ˢ cell v t) ≠ ∞ := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,cell_volume,cell_volume]
    finiteness
  have hf' : volume (f.coord ⁻¹' (cell u s ×ˢ cell v t)) ≠ ∞ :=
    ne_top_of_le_ne_top (by finiteness) hu
  have ha := ENNReal.toReal_mono (by finiteness) hu
  have hb := ENNReal.toReal_mono (by finiteness) hv
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at ha hb
  rw [← cells_volume u v hs ht]
  exact ⟨le_trans (mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ (by positivity)).mpr hb)
    (by positivity)) h₁,h₂.trans (mul_le_mul_of_nonneg_left ha hl.le)⟩

end Flows.Framework.SectionGrid
end

open Set Real MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionGrid
variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M}
    {d : ℕ} {C κ e K : ℝ} {U : CoordinatesMap d S K} {p : Space d}

namespace Region

/-- The patch in the section coordinates. -/
def patch (A : Region S) (U : CoordinatesMap d S K) (p : Space d) (e : ℝ) :=
  {z | U.coord (A.point z) ∈ cube p e}

/-- Measurable coordinates on the patch.
Two measurable sets of labels suffice up to a null set in the patch.
On their entire product both geometric bounds hold. -/
structure Patch (A : Region S) (U : CoordinatesMap d S K) (p : Space d)
    (κ e : ℝ) (f : Affine d K) (X : A.I → Axis d) (Y : A.J → Axis d)
    (I : Set A.I) (J : Set A.J) : Prop where
  chart : 1 ≤ K
  scale : 0 < e
  fst : MeasurableSet I
  snd : MeasurableSet J
  future : Measurable X
  past : Measurable Y
  inside : ∀ᵐ z ∂A.mass, z ∈ A.patch U p e → z ∈ I ×ˢ J
  coordinates : ∀ x ∈ I, ∀ y ∈ J,
    A.point (x,y) ∈ U.domain ∧
    dist (f.coord (U.coord (A.point (x,y)))) (X x,Y y) ≤ 2*K * e^(1+κ)
  estimate : ∀ x ∈ I, ∀ x' ∈ I, ∀ y ∈ J, ∀ z ∈ J, dist (X x) (X x') ≤ e →
    |A.circuit x x' y z + inner ℝ (X x' - X x) (Y z - Y y)| ≤ 10*K^2 * e^(2+κ)

end Region

end Flows.Framework.SectionGrid
end

open Set Real MeasureTheory
noncomputable section
namespace Flows.Framework.SectionGrid
variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M}
    {d : ℕ} {K₀ K κ e b : ℝ}

/-- Metric bounds after the local affine change. -/
theorem CoordinatesMap.compare (U : CoordinatesMap d S K) (hK : 1 ≤ K) (f : Affine d K)
    {p q : M} (hp : p ∈ U.domain ∩ carrier S) (hq : q ∈ U.domain ∩ carrier S) :
    dist (f.coord (U.coord p)) (f.coord (U.coord q)) ≤ K^2 * dist p q ∧
    dist p q ≤ K^2 * dist (f.coord (U.coord p)) (f.coord (U.coord q)) := by
  have he : dist (f.coord (U.coord p)) (f.coord (U.coord q)) =
      ‖f.linear (U.coord p - U.coord q)‖ := by
    rw [dist_eq_norm,Affine.coord,Affine.coord,← map_sub,sub_sub_sub_cancel_right]
  obtain ⟨h₁,h₂⟩ := U.bound p hp q hq
  have hk := zero_le_one.trans hK
  rw [dist_eq_norm] at h₁
  rw [dist_eq_norm (U.coord p)] at h₂
  rw [he,sq,mul_assoc,mul_assoc]
  exact ⟨(f.upper _).trans (mul_le_mul_of_nonneg_left h₁ hk),
    h₂.trans (mul_le_mul_of_nonneg_left (f.lower _) hk)⟩

/-- Affine product in the two coordinate cubes.
The coordinates are the ones used in the two cube restrictions. -/
structure Region.Comparison (A : Region S) (U : CoordinatesMap d S K₀) (K κ e b : ℝ)
    (X : A.I → Axis d) (Y : A.J → Axis d) (u v : Fin d → ℝ) (I : Set A.I) (J : Set A.J) : Prop where
  chart : 1 ≤ K₀
  scale : K₀ ≤ K
  first : ∀ x ∈ I, X x ∈ cell u b
  second : ∀ y ∈ J, Y y ∈ cell v b
  coordinates : ∃ f : Affine d K₀, ∀ x ∈ I, ∀ y ∈ J, A.point (x,y) ∈ U.domain ∧
    dist (f.coord (U.coord (A.point (x,y)))) (X x,Y y) ≤ K * e^(1+κ)
  estimate : ∀ x ∈ I, ∀ x' ∈ I, ∀ y ∈ J, ∀ z ∈ J,
    |A.circuit x x' y z + inner ℝ (X x' - X x) (Y z - Y y)| ≤ K * e^(2+κ)

/-- One retained product with its two estimates.
The sets are subsets of the original future and past spaces.
The future label space already incorporates the support restriction. -/
structure Region.ProductCell (A : Region S) (U : CoordinatesMap d S K) (κ e b δ c D : ℝ)
    (X : A.I → Axis d) (Y : A.J → Axis d) (u v : Fin d → ℝ) (I : Set A.I) (J : Set A.J) : Prop where
  grid : A.Comparison U (10*K^2) κ e b X Y u v I J
  fst : MeasurableSet I
  snd : MeasurableSet J
  future : Tests (A.first.restrict I) X u b δ c D
  past : Tests (A.second.restrict J) Y v b δ c D

end Flows.Framework.SectionGrid
end
