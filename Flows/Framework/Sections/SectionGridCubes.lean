module

public import Flows.Framework.Sections.SectionGridScales

/-! # Local tests on the original product -/

@[expose] public section
open Flows.Framework.SectionCube (Tests)

open Real MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Flows.Framework.SectionGrid
open Sizes
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {S : Surface M} {A : Region S}
    {d : ℕ} {K κ e b δ c D C ρ s N β r a : ℝ}
    {U : CoordinatesMap d S K} {X : A.I → Axis d} {Y : A.J → Axis d}
    {u v : Fin d → ℝ} {I : Set A.I} {J : Set A.J} {H : A.I × A.J → ℝ}

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {R : P × Q → M} {T : P → P → Q → Q → ℝ} {L : ℝ}

/-- Open coordinate cube. -/
def interiorCube (p : Space d) (e : ℝ) : Set (Space d) :=
  {q | ∀ i, q.1 i ∈ Ioo (p.1 i) (p.1 i + e) ∧ q.2 i ∈ Ioo (p.2 i) (p.2 i + e)}

/-- Readings on the two actual projections.
The projections need no measurability. The two readings are Borel for
the induced measurable spaces. The estimates apply to their entire product. -/
def CoordinatesMap.Readings (U : CoordinatesMap d S K) (R : P × Q → M)
    (T : P → P → Q → Q → ℝ) (κ L e : ℝ) (W : Set (Space d)) : Prop :=
  let V := (U.coord ∘ R) ⁻¹' W
  let I := Prod.fst '' V
  let J := Prod.snd '' V
  ∃ (f : Affine d K) (X : P → Axis d) (Y : Q → Axis d),
    Measurable (fun x : I => X x.val) ∧ Measurable (fun y : J => Y y.val) ∧
    (∀ x ∈ I, ∀ y ∈ J, dist (f.coord (U.coord (R (x,y)))) (X x,Y y) ≤ L * e^(1+κ)) ∧
    ∀ x ∈ I, ∀ z ∈ I, ∀ y ∈ J, ∀ v ∈ J,
      |T x z y v + inner ℝ (X z-X x) (Y v-Y y)| ≤ L * e^(2+κ)

/-- Geometric part of the small rectangle assumption.
The first test uses all regular states of the fixed neighborhood. The
second uses the projections on the original product. -/
structure CoordinatesMap.SmallRectangles (U : CoordinatesMap d S K) (R : P × Q → M)
    (T : P → P → Q → Q → ℝ) (κ a C L : ℝ) : Prop where
  inside : range R ⊆ U.domain
  compact : IsCompact (closure (U.coord '' range R))
  contained : closure (U.coord '' range R) ⊆ U.target
  tests : ∀ᶠ e : ℝ in 𝓝[>] 0, ∃ E : Set M, area S E ≤ ENNReal.ofReal (L*e^a) ∧
    (∀ x ∈ admissible S ∩ U.domain, ∀ y ∈ admissible S ∩ U.domain, x ∉ E → y ∉ E →
      dist x y ≤ C*e → (x ∈ range R ↔ y ∈ range R)) ∧
    ∀ p, interiorCube p e ⊆ U.target →
      (∃ x ∈ range R \ E, U.coord x ∈ interiorCube p e) →
      U.Readings R T κ L e (interiorCube p e)

/-- Uniform chart margin. -/
theorem CoordinatesMap.SmallRectangles.margin (h : U.SmallRectangles R T κ a C L)
    (hd : 0 < d) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ x ∈ range R, Metric.ball (U.coord x) (2*d*e) ⊆ U.target := by
  obtain ⟨r,hr,ht⟩ := h.compact.exists_thickening_subset_open U.target_open h.contained
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
    (show 0 < r/(2*d) by positivity))] with e he
  intro x hx y hy
  exact ht (Metric.mem_thickening_iff.mpr ⟨_,subset_closure (mem_image_of_mem U.coord hx),
    hy.trans ((mul_comm _ _).trans_lt ((lt_div_iff₀ (by positivity)).mp he))⟩)

/-- Open enlargement of a closed cube. -/
theorem larger_cube (p : Space d) (he : 0 < e) :
    ∃ q, cube p e ⊆ interiorCube q (2*e) ∧ interiorCube q (2*e) ⊆ cube q (2*e) := by
  let q : Space d := (WithLp.toLp 2 fun i => p.1 i-e/2,WithLp.toLp 2 fun i => p.2 i-e/2)
  refine ⟨q,?_,?_⟩
  · intro z hz i
    change z.1 i ∈ Ioo (p.1 i-e/2) (p.1 i-e/2+2*e) ∧
      z.2 i ∈ Ioo (p.2 i-e/2) (p.2 i-e/2+2*e)
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hz i
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  intro z hz i
  exact ⟨Ioo_subset_Icc_self (hz i).1,Ioo_subset_Icc_self (hz i).2⟩

/-- A full subproduct.
Membership in the original product is imposed before removing any
unsupported labels. The smaller set of regular states records that removal. -/
structure Region.Inclusion (A : Region S) (R : P × Q → M) (T : P → P → Q → Q → ℝ) where
  i : A.I → P
  j : A.J → Q
  fst : Measurable i
  snd : Measurable j
  point : ∀ x y, A.point (x,y) = R (i x,j y)
  circuit : ∀ x z y v, A.circuit x z y v = T (i x) (i z) (j y) (j v)
  regular : Set M
  full : ∀ᵐ x ∂area S, x ∈ regular
  subset : regular ⊆ admissible S
  restore : regular ∩ range R ⊆ A.Q

end Flows.Framework.SectionGrid
end
