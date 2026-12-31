module

public import Flows.Framework.Cancellation.WitnessTests

/-! # Integrated displacement estimate around a witness rectangle -/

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
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
open ProbabilityTheory
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {α r : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω} [IsFiniteMeasure π₀]
    {p : Ω → (X × X) × (ℕ → ι)} {Λ : Ω → ℝ}
    {η β t γ₁ : ℝ}

open Boxes
open EndpointBounds
variable {G : Boxes.Data X Y} {b ρ : ℝ} {w : X → ℝ≥0∞}
    {σ : G.boxes → TripleMeasures X}
    (hg : Geometry T.ν V.stableMeasure Z weights C α r G) (hZ : MeasurableSet Z)
    (h : ∀ P : G.boxes, Witness T.B T.ν V.stableMeasure Z weights G P.val C c γ b β r ρ (σ P))

omit [IsFiniteMeasure π₀] in
/-- Difference of two square integrable profiles.
An almost-everywhere identity on the product suffices
for integrability and the triangle inequality. -/
theorem height_difference {F U W : Ω → ℝ → ℝ}
    (hu : Measurable (uncurry U)) (hw : Measurable (uncurry W))
    (hi : Integrable (fun z => uncurry U z ^ 2) (π₀.prod volume))
    (hj : Integrable (fun z => uncurry W z ^ 2) (π₀.prod volume))
    (he : uncurry F =ᵐ[π₀.prod volume] uncurry U - uncurry W) :
    Integrable (fun z => uncurry F z ^ 2) (π₀.prod volume) ∧
      productHeight π₀ F ≤ productHeight π₀ U + productHeight π₀ W := by
  have hm := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr hi
  have hn := (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mpr hj
  have hf := hu.sub hw
  have hx := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp (hm.sub hn)
  have hy : (fun z => uncurry F z ^ 2) =ᵐ[π₀.prod volume]
      fun z => (uncurry U - uncurry W) z ^ 2 := he.mono fun _ hz => congrArg (· ^ 2) hz
  have hz : productHeight π₀ F = productHeight π₀ (U-W) :=
    congrArg Real.sqrt (integral_congr_ae hy)
  rw [hz,productHeight_lp (F := U-W) hf,productHeight_lp hu,productHeight_lp hw]
  exact ⟨hx.congr hy.symm,lpNorm_sub_le (g := uncurry W) hm (by norm_num)⟩

/-- Norm on either side of the rectangle.
A translation depending on both pasts still disappears
when integrating in height. -/
theorem witnessSide_bound {F : (X × Triple X) × (ℕ → ι) → ℝ → ℝ}
    (hf : Measurable (uncurry F))
    (hi : Integrable (fun z => uncurry F z ^ 2) ((V.witnessMeasure hg hZ h w).prod volume))
    (j : Bool) {τ : (X × Triple X) × ((ℕ → ι) × (ℕ → ι)) → ℝ} (ht : Measurable τ) :
    let U := fun z s => F (witnessSide j z) (s+τ z)
    let m := V.witnessSquare hg hZ h w
    Measurable (uncurry U) ∧ Integrable (fun z => uncurry U z ^ 2) (m.prod volume) ∧
      productHeight m U ≤ productHeight (V.witnessMeasure hg hZ h w) F := by
  intro U m
  have hp := measurable_witnessSide (X := X) (ι := ι) j
  have hm : m.map (witnessSide j) ≤ ENNReal.ofReal 1 • V.witnessMeasure hg hZ h w := by
    rw [ENNReal.ofReal_one,one_smul]
    exact (V.witnessSquare_map hg hZ h w j).le
  have he := height_pullback hp ht zero_le_one hm hf hi
  refine ⟨hf.comp ((hp.comp measurable_fst).prodMk
    (measurable_snd.add (ht.comp measurable_fst))),he.1,?_⟩
  simpa only [Real.sqrt_one,one_mul] using he.2

/-- Height difference at the displacement.
The first future of the triple is held fixed, with height
measured at the first of the two pasts. -/
def rectangleDelta (W : X × (ℕ → ι) → ℝ → ℝ)
    (z : (X × Triple X) × ((ℕ → ι) × (ℕ → ι))) (s : ℝ) :=
  W (z.1.2.1,z.2.1) s - W (z.1.2.1,z.2.1) (s + V.witnessOffset z)

/-- Cost of the displacement.
Apply the rectangle identity on the shared section and
use the original pair norm on the two sides. -/
theorem rectangle_cost [IsFiniteMeasure (T.ν.withDensity w)] (hw : Measurable w)
    (hv : EntryEstimates T v γ₁ D r) (hd : 0 ≤ D) (hr : 0 < r)
    (n : ℕ) {i : ℕ} (hi : 0 < i) (η : ℝ) (ht : 0 < t) :
    let W := V.entryDifference (V.symbolicBoxes G) v n i η t
    let m := V.witnessSquare hg hZ h w
    let π₀ := V.witnessMeasure hg hZ h w
    Integrable (fun z => uncurry (V.rectangleDelta W) z ^ 2) (m.prod volume) ∧
      productHeight m (V.rectangleDelta W) ≤ 2 * productHeight π₀ (pairGap W ∘ initialPair true) := by
  intro W m π₀
  let _ : IsFiniteMeasure π₀ := V.witness_finite hg hZ h hw
  let _ : IsFiniteMeasure m := V.witnessSquare_finite hg hZ h hw
  let F := pairGap W ∘ initialPair true
  let τ := fun z : (X × Triple X) × ((ℕ → ι) × (ℕ → ι)) =>
    T.B.shift z.1.2.2.1 (V.π z.2.2) - T.B.shift z.1.2.2.1 (V.π z.2.1)
  have hτ : Measurable τ := by
    have hx : Measurable (fun z : (X × Triple X) × ((ℕ → ι) × (ℕ → ι)) => z.1.2.2.1) := by fun_prop
    exact (T.shift.comp (hx.prodMk (V.measurable.comp measurable_snd.snd))).sub
      (T.shift.comp (hx.prodMk (V.measurable.comp measurable_snd.fst)))
  have hB := V.symbolic_geometry hg
  obtain ⟨hu,hb⟩ := V.entryDifference_bounds hB hv n i η ht
  have hf : Measurable (uncurry F) := measurable_pairGap hu (measurable_initial true).1
  have hs (z) : Measurable (W z) := hu.comp (measurable_const.prodMk measurable_id)
  have hj := (HeightBound.product (m := π₀) hf (fun z =>
    (hb (pairEndpoint false (initialPair true z))).difference
      (hb (pairEndpoint true (initialPair true z))) (hs _) (hs _)) (by positivity)).1
  obtain ⟨ha,ha',ha''⟩ := V.witnessSide_bound hg hZ h hf hj false
    (measurable_const (a := (0:ℝ)))
  obtain ⟨hc,hc',hc''⟩ := V.witnessSide_bound hg hZ h hf hj true hτ
  rw [two_mul]
  suffices he : uncurry (V.rectangleDelta W) =ᵐ[m.prod volume]
      uncurry (fun z s => F (witnessSide false z) (s+0)) -
      uncurry (fun z s => F (witnessSide true z) (s+τ z)) by
    obtain ⟨hx,hy⟩ := height_difference ha hc ha' hc' he
    exact ⟨hx,hy.trans (add_le_add ha'' hc'')⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (V.witnessSquare_inside (w := w) hg hZ h)] with z hz
  obtain ⟨P,hP,_,hx,hz,hy,hy'⟩ := hz
  simp only [Pi.sub_apply,uncurry,add_zero]
  exact V.rectangle_gap hB hP hx hz hy hy' v n hi η t z.2

end
end Flows.Framework.YoungStructure.Realization
