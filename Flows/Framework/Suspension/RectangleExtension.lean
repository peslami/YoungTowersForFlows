module

public import Flows.Framework.Suspension.RectangleCoding
public import Flows.Framework.Suspension.RectangleDistortion

/-! # Natural extension and coding of an invariant rectangle

The integrated weights give a natural extension. The itinerary
identification then gives geometric coding for every realization
of this extension, including on incomplete coordinate spaces.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.RectangleLaw
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {F : X → X} {A : ι → Set X}
    {R : X × Y → X × Y} {μ : Measure X} {ν : Measure Y} {m : Measure (X × Y)}
    {H : X × Y → ℝ} (D : RectangleLaw B F A R μ ν m H)
include D
open Past Topology
variable [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] {C a K lam ζ : ℝ}

/-- Lemma 2.6(i) (Invariant rectangle). The strip law includes
invariance of the future measure and the Gibbs integral identity.
The coding recovers both the rectangle and the past marginal. -/
theorem extension (hx : BorelCoordinate X) (hy : BorelCoordinate Y)
    (hμ : μ univ = 1) (hν : ν univ = 1) (hs : μ.IsOpenPosMeasure)
    (hu : ∀ p, H p ≤ C) (ha : 0 < a) (hl : ∀ p, a ≤ H p)
    (hK : 0 ≤ K) (hh : ∀ x x' y, |H (x,y) - H (x',y)| ≤ K * dist x x' ^ ζ)
    (h0 : 0 < lam) (h1 : lam < 1) (hz : 0 < ζ)
    (hf : ∀ i x x', dist (B.inverse i x) (B.inverse i x') ≤ lam * dist x x')
    (hp : ∀ i y v, dist (B.stable i y) (B.stable i v) ≤ lam * dist y v) :
    StripLaw B (weight B ν H) F A μ ∧
    Past.Distortion B (weight B ν H) lam ζ (K / a) ∧
    Nonempty (NaturalExtension B (weight B ν H) F A μ ζ) ∧
    ∀ E : NaturalExtension B (weight B ν H) F A μ ζ,
      ∃ π : (ℕ → ι) → Y, Measurable π ∧
        (∀ᵐ u ∂E.m.snd, ∀ v, Tendsto (fun n => B.prefix (pastWord u n) v) atTop (𝓝 (π u))) ∧
        MeasurePreserving (fun p => (p.1,π p.2)) E.m m ∧ MeasurePreserving π E.m.snd ν := by
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.one_lt_top⟩
  let _ := hy.standard
  have hcov : μ (⋃ i, A i) ≠ 0 := by
    have he : (⋃ i, A i) =ᵐ[μ] (univ : Set X) :=
      D.cover.mono fun _ h => ⟨fun _ => trivial,fun _ => h⟩
    rw [measure_congr he,hμ]
    exact one_ne_zero
  obtain ⟨_,h⟩ := nonempty_of_measure_ne_zero hcov
  obtain ⟨i,_⟩ := mem_iUnion.mp h
  let _ : Nonempty ι := ⟨i⟩
  obtain ⟨y,_⟩ := nonempty_of_measure_ne_zero (hν.trans_ne one_ne_zero)
  have g := D.strips hu ha hl
  have d := D.distortion hu ha hl hK hh h0 h1 hz hx.2.2.2 hf
  exact ⟨g,d,g.exists_naturalExtension d hμ,fun E =>
    D.coding hx hy hμ E ⟨h0.le,h1,hy.2.2.2,hp⟩ y⟩

end Flows.Framework.RectangleLaw
