module

public import Flows.Framework.Sections.SectionCubeEndpoints
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Volume ratios and normalized tests for section grids -/

@[expose] public section
open Flows.Framework.SectionCube (Tests)
open MeasureTheory
noncomputable section
namespace Flows.Framework.SectionGrid.Sizes
variable {C : ℝ}

/-- Canceling the common mass. Use the density bound twice. -/
theorem cancel_density {x y z m n c D q : ℝ} (hc : 1 ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : 0 < m) (hq : 0 ≤ q) (hp : 0 ≤ c) (hd : 0 ≤ D)
    (hm' : C⁻¹ * (x*y) ≤ m ∧ m ≤ C * (x*y))
    (hn' : C⁻¹ * (z*y) ≤ n ∧ n ≤ C * (z*y))
    (hb : c*q*m ≤ n ∧ n ≤ D*q*m) :
    0 < x ∧ c / C^2 * q ≤ z/x ∧ z/x ≤ D * C^2 * q := by
  have hC := zero_lt_one.trans_le hc
  have hxy : 0 < x*y := pos_of_mul_pos_right (hm.trans_le hm'.2) hC.le
  have h₁ := pos_of_mul_pos_left hxy hy
  have h₂ := pos_of_mul_pos_right hxy hx
  refine ⟨h₁,(le_div_iff₀ h₁).mpr ?_,(div_le_iff₀ h₁).mpr ?_⟩
  · apply le_of_mul_le_mul_left _ (mul_pos hC h₂)
    calc
      _ = c*q*(C⁻¹ * (x*y)) := by field_simp
      _ ≤ c*q*m := mul_le_mul_of_nonneg_left hm'.1 (by positivity)
      _ ≤ C * (z*y) := hb.1.trans hn'.2
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ (mul_pos (inv_pos.mpr hC) h₂)
    calc
      _ = C⁻¹ * (z*y) := by ring
      _ ≤ D*q*m := hn'.1.trans hb.2
      _ ≤ D*q*(C*(x*y)) := mul_le_mul_of_nonneg_left hm'.2 (by positivity)
      _ = _ := by field_simp

end Flows.Framework.SectionGrid.Sizes
end

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionGrid

variable {d : ℕ} {u p : Fin d → ℝ} {b s δ c D C : ℝ}
    {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {I : Set X} {F : X → EuclideanSpace ℝ (Fin d)}

/-- Half-open cubes and their inverse images in a patch. -/
def cell (u : Fin d → ℝ) (b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∀ j, z j ∈ Ico (u j) (u j+b)}

/-- Coordinate slice of a patch. -/
def portion (I : Set X) (F : X → EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ) (b : ℝ) :=
  I ∩ F ⁻¹' cell u b

/-- Measurability and inclusion of test cubes. -/
theorem cell_borel (u : Fin d → ℝ) (b : ℝ) : MeasurableSet (cell u b) := by
  unfold cell
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun j =>
    (PiLp.continuous_apply 2 _ j).measurable measurableSet_Ico

/-- Inclusion of coordinate cubes. -/
theorem nested_cells (h : ∀ j, u j ≤ p j ∧ p j+s ≤ u j+b) : cell p s ⊆ cell u b :=
  fun _ hx j => ⟨(h j).1.trans (hx j).1,(hx j).2.trans_le (h j).2⟩

/-- Volume ratios in dimension d.
Only one side of the product is decreased. -/
theorem compare_volumes {m n : ℝ} (hc : 0 < c) (hD : 0 < D) (hb : 0 < b)
    (hs : 0 ≤ s) (hm : m ∈ Icc (c*(b^d*b^d)) (D*(b^d*b^d)))
    (hn : n ∈ Icc (c*(s^d*b^d)) (D*(s^d*b^d))) :
    n ∈ Icc (c/D*(s/b)^d*m) (D/c*(s/b)^d*m) := by
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left hm.2 (show 0 ≤ c/D*(s/b)^d by positivity))
    rw [div_pow]
    exact le_trans (le_of_eq (by field_simp)) hn.1
  · apply hn.2.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hm.1 (by positivity))
    rw [div_pow]
    exact le_of_eq (by field_simp)

/-- Cube estimates for one marginal.
The product estimate uses the mass of the opposite fixed portion.
Normalization cancels when comparing a test cube to the whole cube. -/
theorem measure_tests (hd : 0 < d) (hδ : 0 < δ) (hb : δ/(200*d) ≤ b)
    (hc : 0 < c) (hD : 0 < D) (hC : 1 ≤ C) (hi : MeasurableSet I) (hf : Measurable F)
    (m : Set X → ℝ) {y : ℝ} (hy : 0 ≤ y)
    (hm : ∀ V ⊆ portion I F u b, MeasurableSet V →
      C⁻¹ * (ν.real V * y) ≤ m V ∧ m V ≤ C * (ν.real V * y))
    (hv : ∀ p s, δ/(200*d) ≤ s → (∀ j, u j ≤ p j ∧ p j+s ≤ u j+b) →
      m (portion I F p s) ∈ Icc (c*(s^d*b^d)) (D*(s^d*b^d))) :
    Tests (ν.restrict (portion I F u b)) F u b δ (c/D/C^2) (D/c*C^2) := by
  have hs : 0 < δ/(200*d) := by positivity
  have hp := hs.trans_le hb
  have h₀ := hv u b hb fun j => ⟨le_rfl,le_rfl⟩
  have h₁ : 0 < m (portion I F u b) := lt_of_lt_of_le (by positivity) h₀.1
  have h₂ := hi.inter (hf (cell_borel u b))
  have h₃ := hm _ Subset.rfl h₂
  have h₄ : 0 < ν.real (portion I F u b) := pos_of_mul_pos_left
    (pos_of_mul_pos_right (h₁.trans_le h₃.2) (zero_le_one.trans hC)) hy
  refine ⟨hf,?_,?_,?_⟩
  · rw [Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos_iff.mp h₄ |>.1
  · filter_upwards [ae_restrict_mem h₂] with x hx
    exact hx.2
  intro p s hps hsub
  have hsp := hs.trans_le hps
  have hv' := hv p s hps hsub
  have h₅ := hm (portion I F p s) (inter_subset_inter_right _ (preimage_mono (nested_cells hsub)))
    (hi.inter (hf (cell_borel p s)))
  have h₆ := compare_volumes hc hD hp hsp.le h₀ hv'
  obtain ⟨_,hl,hu⟩ := Sizes.cancel_density hC measureReal_nonneg hy h₁ (by positivity)
    (div_nonneg hc.le hD.le) (div_nonneg hD.le hc.le) h₃ h₅ h₆
  have he : F ⁻¹' cell p s ∩ portion I F u b = portion I F p s := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,nested_cells hsub h.2⟩⟩
  change ν.restrict _ (F ⁻¹' cell p s) ∈ _
  rw [Measure.restrict_apply_univ,Measure.restrict_apply (hf (cell_borel p s)),he]
  have hl' := ENNReal.ofReal_le_ofReal ((le_div_iff₀ h₄).mp hl)
  have hu' := ENNReal.ofReal_le_ofReal ((div_le_iff₀ h₄).mp hu)
  rw [ENNReal.ofReal_mul' measureReal_nonneg,ofReal_measureReal,ofReal_measureReal] at hl' hu'
  exact ⟨hl',hu'⟩

end Flows.Framework.SectionGrid
end

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionGrid

variable {d : ℕ} {u p : Fin d → ℝ} {b : ℝ} {x y : EuclideanSpace ℝ (Fin d)}

/-- Euclidean diameter from coordinate bounds. -/
theorem diameter_of_coordinates (hb : 0 ≤ b) (h : ∀ i, |x i - y i| ≤ b) : dist x y ≤ d*b := by
  rw [← sq_le_sq₀ dist_nonneg (by positivity),EuclideanSpace.dist_sq_eq]
  calc
    _ ≤ ∑ _i : Fin d, b^2 := Finset.sum_le_sum fun i _ => by
      rw [Real.dist_eq]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
    _ = (d:ℝ)*b^2 := by simp
    _ ≤ (d*b)^2 := by
      rw [mul_pow]
      gcongr
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) d

/-- Diameter of a half-open cube. -/
theorem cell_diameter (hb : 0 ≤ b) (hx : x ∈ cell u b) (hy : y ∈ cell u b) :
    dist x y ≤ d*b := by
  apply diameter_of_coordinates hb
  intro i
  rw [abs_sub_le_iff]
  constructor <;> linarith only [(hx i).1,(hx i).2,(hy i).1,(hy i).2]

/-- Volume of a product of coordinate intervals. -/
theorem label_volume (s : Fin d → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ s i} = ∏ i, volume (s i) := by
  have hm : MeasurableSet (Set.pi univ s) := MeasurableSet.univ_pi hs
  have he : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ s i} =
      WithLp.ofLp ⁻¹' Set.pi univ s := by
    ext x
    simp [Set.mem_pi]
  rw [he,(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hm.nullMeasurableSet,
    volume_pi_pi]

/-- Exact volume of a test cube and of a product of two test cubes. -/
theorem cell_volume (u : Fin d → ℝ) (b : ℝ) :
    volume (cell u b) = ENNReal.ofReal b ^ d := by
  unfold cell
  rw [label_volume _ fun _ => measurableSet_Ico]
  simp [Real.volume_Ico]

/-- Volume of a product of two test cubes. -/
theorem cells_volume (u p : Fin d → ℝ) {s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    volume.real (cell u b ×ˢ cell p s) = b^d*s^d := by
  rw [measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,cell_volume,cell_volume]
  simp [ENNReal.toReal_mul,ENNReal.toReal_pow,hb,hs]

end Flows.Framework.SectionGrid
end
