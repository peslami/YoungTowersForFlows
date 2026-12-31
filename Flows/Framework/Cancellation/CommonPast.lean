module

public import Flows.Framework.Sections.SectionDensity

/-! # Common replacement and the two remainders -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
open Boxes
variable {D : Boxes.Data X Y} {Z : Set X} {W : Set (X → ℝ≥0∞)}
    {C α β b r : ℝ} {x z : X} {y v : ℕ → ι}
variable {S : Set (ℕ → ι)} {δ : ℝ}

/-- Common part on a section.
Integrate the minimum of the normalized densities against
the restriction of the past marginal. -/
def commonPast (S : Set (ℕ → ι)) (x z : X) :=
  (V.E.m.snd.restrict S).withDensity fun v =>
    ENNReal.ofReal (min (V.sectionDensity S x v) (V.sectionDensity S z v))

/-- Remainder at the first endpoint.
Interchanging the two futures gives the other remainder. -/
def pastLoss (S : Set (ℕ → ι)) (x z : X) :=
  (V.E.m.snd.restrict S).withDensity fun v =>
    ENNReal.ofReal (V.sectionDensity S x v -
      min (V.sectionDensity S x v) (V.sectionDensity S z v))

/-- Measurable family of densities.
Evaluate the measure on a fixed set by integrating the
jointly measurable density against a fixed restriction. -/
theorem measurable_past_density {f : X × X → (ℕ → ι) → ℝ}
    (hf : Measurable (uncurry f)) (S : Set (ℕ → ι)) :
    Measurable (fun p => (V.E.m.snd.restrict S).withDensity
      (fun v => ENNReal.ofReal (f p v))) := by
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  apply Measure.measurable_of_measurable_coe
  intro U hu
  simp only [withDensity_apply _ hu]
  exact hf.ennreal_ofReal.lintegral_prod_right'

/-- Joint measurability of both parts.
The two futures enter the densities separately. -/
theorem measurable_commonPast (hs : MeasurableSet S) :
    Measurable (uncurry (V.commonPast S)) ∧ Measurable (uncurry (V.pastLoss S)) := by
  have hm := V.measurable_sectionDensity hs
  have hx : Measurable (fun p : (X × X) × (ℕ → ι) => V.sectionDensity S p.1.1 p.2) :=
    hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hz : Measurable (fun p : (X × X) × (ℕ → ι) => V.sectionDensity S p.1.2 p.2) :=
    hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact ⟨V.measurable_past_density (f := fun p v =>
    min (V.sectionDensity S p.1 v) (V.sectionDensity S p.2 v)) (hx.min hz) S,
    V.measurable_past_density (f := fun p v => V.sectionDensity S p.1 v -
      min (V.sectionDensity S p.1 v) (V.sectionDensity S p.2 v)) (hx.sub (hx.min hz)) S⟩

/-- Symmetry.
The same measure supplies a common past to both endpoints. -/
theorem commonPast_comm (S : Set (ℕ → ι)) (x z : X) :
    V.commonPast S x z = V.commonPast S z x := by
  unfold commonPast
  simp only [min_comm]

/-- Exact decomposition.
Adding the first remainder restores the normalized conditional
measure of the first endpoint. -/
theorem commonPast_add (hs : MeasurableSet S) (x z : X) :
    V.commonPast S x z + V.pastLoss S x z = pastMeasure (V.E.K x) S := by
  have hm (a : X) : Measurable (V.sectionDensity S a) :=
    (V.measurable_sectionDensity hs).comp (measurable_const.prodMk measurable_id)
  unfold commonPast pastLoss
  rw [← withDensity_add_left ((hm x).min (hm z)).ennreal_ofReal,
    ← V.sectionDensity_measure hs]
  congr 1
  funext v
  rw [Pi.add_apply,← ENNReal.ofReal_add
    (le_min (V.sectionDensity_nonneg S x v) (V.sectionDensity_nonneg S z v))
    (sub_nonneg.mpr (min_le_left _ _)),add_sub_cancel]

/-- Domination at both endpoints.
Each normalized section measure contains the common part. -/
theorem commonPast_le (hs : MeasurableSet S) (x z : X) :
    V.commonPast S x z ≤ pastMeasure (V.E.K x) S ∧
    V.commonPast S x z ≤ pastMeasure (V.E.K z) S := by
  have h (a c : X) : V.commonPast S a c ≤ pastMeasure (V.E.K a) S := by
    rw [← V.commonPast_add hs a c]
    exact fun U => by rw [add_apply]; exact le_self_add
  exact ⟨h x z,(V.commonPast_comm S x z).le.trans (h z x)⟩

/-- Common mass.
The bound by one includes sections with vanishing mass. -/
theorem commonPast_mass (hs : MeasurableSet S) (x z : X) :
    V.commonPast S x z univ ≤ 1 := by
  let _ : IsFiniteMeasure (V.E.K x) := ⟨by rw [V.E.normalized]; exact ENNReal.one_lt_top⟩
  refine ((V.commonPast_le hs x z).1 univ).trans ?_
  by_cases hz : V.E.K x S = 0
  · simp [pastMeasure,Measure.restrict_eq_zero.mpr hz]
  exact (past_mass (pos_of_ne_zero hz)).le

/-- Admissibility of the common replacement.
Restrict to the symbolic inverse image of the geometric past
factor. Absolute continuity allows use of the pair estimates. -/
theorem commonPast_step (hg : Geometry T.ν V.stableMeasure Z W C α r D)
    (h : V.PairReady D C b β r x z y)
    (hf : Follows T.B V.stableMeasure D C b β r x z)
    {P : Set X × Set Y} (hp : P ∈ D.boxes) (hx : x ∈ P.1) (hz : z ∈ P.1)
    (hy : V.π y ∈ P.2) :
    ∀ᵐ v ∂V.commonPast (V.π ⁻¹' P.2) x z, V.PairStep D C b β r x z y v := by
  have ha : V.commonPast (V.π ⁻¹' P.2) x z ≪ V.E.m.snd.restrict (V.π ⁻¹' P.2) :=
    withDensity_absolutelyContinuous _ _
  exact h.replace hg hf hp hx hz hy (ha.trans Measure.absolutelyContinuous_restrict)
    (ha.ae_le (ae_restrict_mem ((hg.measurable P hp).2.preimage V.measurable)))

end
end Flows.Framework.YoungStructure.Realization
