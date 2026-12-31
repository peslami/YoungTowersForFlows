module

public import Flows.Anosov.Plante.PlanteMass

/-! # Additivity and transport of transverse mass -/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {U V : Set (G.level 0)}

section
open Square
variable (P Q : G.Square) (a : Axis) (n : ℕ)

/-- Union of marked label sets.
Separate witnesses according to the two subsets. -/
theorem Square.labels_union : P.labels Q a n (U ∪ V) = P.labels Q a n U ∪ P.labels Q a n V := by
  unfold labels
  rw [← image_union]
  congr 1
  ext
  simp only [mem_ofPred_eq,mem_union]
  tauto

/-- Containment in the projection.
Forget the marking condition. -/
theorem Square.labels_sub : P.labels Q a n U ⊆ Q.coord a '' (Q.region ∩ U) :=
  image_mono fun _ h => ⟨h.1,h.2.2⟩

end

section
open Cover
variable (B : G.Cover) (Q R : G.Square) (a : Axis)

/-- Subadditivity.
Apply the union bound for finite cardinalities. -/
theorem Cover.subadditive :
    B.mass Q a (U ∪ V) ≤ B.mass Q a U + B.mass Q a V := by
  refine (B.has_average Q a _).mono ((B.has_average Q a U).add (B.has_average Q a V)) ?_
  intro n
  unfold ratio Square.count
  rw [B.base.labels_union,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast ncard_union_le _ _) (by positivity)

/-- Additivity for disjoint projections.
Disjoint sets of labels give an exact count. -/
theorem Cover.additive (h : Disjoint (Q.coord a '' (Q.region ∩ U)) (Q.coord a '' (Q.region ∩ V))) :
    B.mass Q a (U ∪ V) = B.mass Q a U + B.mass Q a V := by
  refine (B.has_average Q a _).unique ?_
  convert (B.has_average Q a U).add (B.has_average Q a V) using 1
  funext n
  have hd := h.mono (B.base.labels_sub Q a n) (B.base.labels_sub Q a n)
  unfold ratio Square.count
  rw [B.base.labels_union,ncard_union_eq hd (B.base.labels_finite _ _ _ _)
    (B.base.labels_finite _ _ _ _),Nat.cast_add,add_div]

/-- Shift of the return index.
Iterate the shift identity for bounded averages. -/
theorem Cover.shifted (U : Set (G.level 0)) (k : ℕ) :
    HasAverage (fun n => B.ratio Q a U (n+k)) (B.mass Q a U) := by
  induction k with
  | zero => exact B.has_average Q a U
  | succ k ih =>
    obtain ⟨C,hC⟩ := B.ratio_bounds Q a U
    convert ih.next (fun n => hC (n+k)) using 1
    funext n
    exact congrArg (B.ratio Q a U) (show n+k.succ = n+1+k by omega)

/-- Transport estimate.
Use the comparison of image counts and growth of the total. -/
theorem Cover.transport (k : ℕ) (hU : U ⊆ Q.region)
    (h : ∀ x ∈ U, ∀ y ∈ U, Q.coord a x = Q.coord a y →
      R.coord a (G.moveInt (a.step k) x) = R.coord a (G.moveInt (a.step k) y)) :
    B.mass R a (G.moveInt (a.step k) '' U) ≤ (B.growth a k).choose * B.mass Q a U := by
  refine (B.has_average R a _).mono ((B.shifted Q a U k).scale _) ?_
  intro n
  have hp : 0 < (B.total a n : ℝ) := by exact_mod_cast B.total_positive a n
  have hq : 0 < (B.total a (n+k) : ℝ) := by exact_mod_cast B.total_positive a (n+k)
  have hm : (B.total a (n+k) : ℝ) ≤ (B.growth a k).choose * (B.total a n : ℝ) := by
    exact_mod_cast (B.growth a k).choose_spec n
  refine (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (B.base.count_image_le Q R a n k hU h)) hp.le).trans ?_
  unfold ratio
  rw [← mul_div_assoc,div_le_div_iff₀ hp hq,mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- Change of square.
Compare labels at zero return time. -/
theorem Cover.change (hU : U ⊆ Q.region)
    (h : ∀ x ∈ U, ∀ y ∈ U, Q.coord a x = Q.coord a y → R.coord a x = R.coord a y) :
    B.mass R a U ≤ B.mass Q a U := by
  refine (B.has_average R a U).mono (B.has_average Q a U) ?_
  intro n
  have hs := B.base.count_image_le Q R a n 0 hU
    (by simpa only [show a.step 0 = 0 by cases a <;> simp [Axis.step],moveInt_zero] using h)
  rw [show a.step 0 = 0 by cases a <;> simp [Axis.step],show G.moveInt 0 = id by
    funext x; exact moveInt_zero x,Set.image_id] at hs
  exact div_le_div_of_nonneg_right (by exact_mod_cast hs) (by positivity)

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
