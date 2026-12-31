module

public import Flows.Framework.Cancellation.LastWidth
public import Flows.Framework.Cancellation.WidthBalance

/-! # Cancellation after the last complete block -/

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
variable {G : Boxes.Data X Y} {b ρ σ A : ℝ} {k : ℕ}
    {q : Measure ((X × X) × (ℕ → ι))}

open EndpointBounds


/-- Removal of the visit weight.
The weight dominates one at every future. Taking the full
stable average does not increase the unweighted norm. -/
theorem stable_entry_le (h : Geometry ν μ Z weights D α r B)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (n i : ℕ) :
    productHeight T.ν (V.stableTransfer (n+i) v) ≤
      productHeight (V.visitMeasure H ε) (V.entryIterate B v n i) := by
  have hμ : V.E.m ≤ V.visitMeasure H ε := by
    calc
      _ = V.E.m.withDensity (fun _ => 1) := withDensity_one.symm
      _ ≤ _ := withDensity_mono (Eventually.of_forall fun p =>
        ENNReal.one_le_ofReal.mpr (H.lower ε p.1))
  obtain ⟨⟨hm,hi⟩,he⟩ := V.entryIterate_average h hv n i
  have hj := (HeightBound.product (m := V.visitMeasure H ε) hm
    (fun z => (V.entryIterate_bounds h hv n i z).1) hc).1
  rw [Nat.add_comm n i]
  apply Real.sqrt_le_sqrt
  refine le_trans (integral_congr_ae (he.symm.mono fun _ hx => congrArg (· ^ 2) hx)).le ?_
  exact (V.fullAverage_square hm hi).2.trans (integral_mono_measure
    (Measure.prod_mono hμ le_rfl) (Eventually.of_forall fun _ => sq_nonneg _) hj)

/-- Cancellation from a width bound.
Choose the height interval using the gain in the exponent
at the last complete block. -/
theorem cancellation_of_width (h : Geometry ν μ Z weights D α r B)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    {δ : ℝ} {j : ℕ} (hu : u.Amplitude γ 1) (hj : 0 < j)
    (hv : EntryEstimates T (T.entry u w Q j) γ C (dyadicWidth Q j))
    (hc : 0 ≤ C) (hδ : 0 < δ) (hδη : δ < η) (hη : η < 1)
    (hr : dyadicWidth Q j ≤ 1) (hK : 0 ≤ K) (n i : ℕ)
    (hw : V.entryWidth (V.visitMeasure H ε) B (T.entry u w Q j) n i η ≤
      K*(dyadicWidth Q j)^(-η+δ)) :
    productHeight T.ν (V.stableTransfer (n+i) (T.entry u w Q j)) ≤
      2*(2*Real.sqrt H.C+K)*(dyadicWidth Q j)^(δ/2) := by
  have hp : 0 < dyadicWidth Q j := by unfold dyadicWidth; positivity
  have hm : Real.sqrt ((V.visitMeasure H ε).real univ) ≤ Real.sqrt H.C :=
    Real.sqrt_le_sqrt (V.weightedBase_visit H ⟨ε,rfl⟩).2
  obtain ⟨hb,hb',hx⟩ := width_balance hδ hδη hη hp hr (Real.sqrt_nonneg H.C) hK hw
  refine (V.stable_entry_le h H ε hv hc n i).trans
    ((V.entryIterate_width h hu hj hv hc (hδ.trans hδη).le hη.le hb hb' n i).trans
      (le_trans ?_ hx))
  gcongr

end
end Flows.Framework.YoungStructure.Realization
