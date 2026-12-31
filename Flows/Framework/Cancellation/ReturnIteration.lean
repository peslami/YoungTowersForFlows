module

public import Flows.Framework.Cancellation.TransferPowers

/-! # Inserting past averages between returns -/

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

/-- Square integrable representative.
Use jointly measurable representatives throughout the iteration.
The height integral uses Lebesgue measure on the whole line. -/
def SquareProfile (U : X × (ℕ → ι) → ℝ → ℝ) : Prop :=
  Measurable (uncurry U) ∧ Integrable (fun z => uncurry U z ^ 2) (V.E.m.prod volume)

/-- Transport preserves square integrability.
The square of the transported profile is the transport of the square. -/
theorem SquareProfile.transport {V : T.Realization} (h : V.SquareProfile U) (n : ℕ) :
    V.SquareProfile (V.transported U n) :=
  ⟨V.measurable_transport h.1 n,V.transport_integrable (U := fun p s => U p s ^ 2) h.2 n⟩

/-- Initial profile in unstable heights.
The projection to the future coordinate and the translation
by the negative shift preserve the product integral. -/
theorem square_atUnstable (hm : Measurable (uncurry v))
    (hi : Integrable (fun p => uncurry v p ^ 2) (T.ν.prod volume)) :
    V.SquareProfile (V.atUnstable v) := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have hp : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  have he := hp.skew_product (μc := (volume : Measure ℝ))
    (g := fun p s => s-T.B.shift p.1 (V.π p.2))
    (measurable_snd.sub (T.shift.comp ((measurable_fst.comp measurable_fst).prodMk
      (V.measurable.comp (measurable_snd.comp measurable_fst)))))
    (Eventually.of_forall fun p =>
      (measurePreserving_sub_right volume (T.B.shift p.1 (V.π p.2))).map_eq)
  exact ⟨V.measurable_atUnstable hm,he.integrable_comp_of_integrable hi⟩

/-- Initial full average.
Changing back to stable heights recovers the input pointwise. -/
theorem fullAverage_initial (v : X → ℝ → ℝ) :
    V.fullAverage (V.atUnstable v) = v := by
  funext x s
  let _ : IsFiniteMeasure (V.E.K x) := ⟨by rw [V.E.normalized]; exact ENNReal.one_lt_top⟩
  simp [fullAverage,stableMean,stableCoordinates,atUnstable,integral_const,
    Measure.real,V.E.normalized]

/-- Properties of the inserted operator.
The iteration uses preservation of square integrability and
of the full stable average at almost every future and height. -/
def PreservesAverage
    (A : (X × (ℕ → ι) → ℝ → ℝ) → X × (ℕ → ι) → ℝ → ℝ) : Prop :=
  ∀ U, V.SquareProfile U → V.SquareProfile (A U) ∧
    uncurry (V.fullAverage (A U)) =ᵐ[T.ν.prod volume] uncurry (V.fullAverage U)

/-- Iteration with intermediate averaging.
After the initial block of n returns, each further step applies
one return and then the inserted operator. Its full average is
the stable transfer at the total number of returns. -/
theorem iterate_average {A : (X × (ℕ → ι) → ℝ → ℝ) → X × (ℕ → ι) → ℝ → ℝ}
    (ha : V.PreservesAverage A) (hu : V.SquareProfile U) (n i : ℕ) :
    let W := (fun F => A (V.transported F 1))^[i] (V.transported U n)
    V.SquareProfile W ∧ uncurry (V.fullAverage W) =ᵐ[T.ν.prod volume]
      uncurry (V.stableTransfer (i+n) (V.fullAverage U)) := by
  have hp := V.stable_coordinates_preserve
  have hm : Measurable (uncurry (V.fullAverage U)) :=
    V.measurable_stableMean (U := V.stableCoordinates U) (hu.1.comp hp.measurable)
  induction i with
  | zero =>
    rw [Nat.zero_add]
    exact ⟨hu.transport n,V.fullAverage_returns hu.1 hu.2 n⟩
  | succ i ih =>
    rw [iterate_succ_apply',Nat.succ_add]
    obtain ⟨hw,he⟩ := ih
    obtain ⟨hj,hk⟩ := ha _ (hw.transport 1)
    exact ⟨hj,hk.trans ((V.fullAverage_one hw.1 hw.2).trans
      ((V.transfer_congr he 1).trans (V.transfer_succ hm
        (V.fullAverage_square hu.1 hu.2).1 (i+n)).symm))⟩

/-- Average of the iterated entry profile.
For the stable input the first conversion to unstable heights
cancels when taking the full average. -/
theorem iterate_entry {A : (X × (ℕ → ι) → ℝ → ℝ) → X × (ℕ → ι) → ℝ → ℝ}
    {r : ℝ} (ha : V.PreservesAverage A) (hv : EntryEstimates T v γ C r) (n i : ℕ) :
    let W := (fun F => A (V.transported F 1))^[i] (V.transported (V.atUnstable v) n)
    V.SquareProfile W ∧ uncurry (V.fullAverage W) =ᵐ[T.ν.prod volume]
      uncurry (V.stableTransfer (i+n) v) := by
  have hi := (HeightBound.family_square T.mass hv.measurable hv.height).1
  have he := V.iterate_average ha (V.square_atUnstable hv.measurable hi) n i
  rw [V.fullAverage_initial] at he
  exact he

end
end Flows.Framework.YoungStructure.Realization
