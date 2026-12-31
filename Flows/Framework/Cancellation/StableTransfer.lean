module

public import Flows.Framework.Cancellation.StableMeanNorm

/-! # Transfer at an arbitrary stable return depth -/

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

/-- Inverse return in stable heights.
The elapsed stable time is the sum of the preceding stable roofs. -/
def stableReturn (T : YoungStructure ψ X Y ι) (n : ℕ) (z : (X × (ℕ → ι)) × ℝ) :=
  ((backward T.B)^[n] z.1,z.2 + preceding (T := T) n z.1)

/-- Invariance in stable heights.
The base is invariant under each inverse iterate and the height
coordinate is translated at each fixed base point. -/
theorem stableReturn_preserves (n : ℕ) :
    MeasurePreserving (stableReturn T n) (V.E.m.prod volume) (V.E.m.prod volume) := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  exact (V.E.inverse_preserves.iterate n).skew_product
    (g := fun p s => s+preceding (T := T) n p)
    (measurable_snd.add ((measurable_preceding n).comp measurable_fst))
    (Eventually.of_forall fun p =>
      (measurePreserving_add_right volume (preceding (T := T) n p)).map_eq)

/-- Projection after a return.
Forget the past after transporting the height. -/
theorem return_projection (n : ℕ) :
    MeasurePreserving (fun z => ((stableReturn T n z).1.1,(stableReturn T n z).2))
      (V.E.m.prod volume) (T.ν.prod volume) := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have hp : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  have he := hp.skew_product (μc := (volume : Measure ℝ)) (g := fun _ s => s)
    measurable_snd (Eventually.of_forall fun _ => Measure.map_id)
  exact he.comp (V.stableReturn_preserves n)

/-- Stable transfer.
Pull the profile back through n inverse returns and integrate
in the past at each fixed future and height. -/
def stableTransfer (n : ℕ) (v : X → ℝ → ℝ) :=
  V.stableMean (fun p s => v (stableReturn T n (p,s)).1.1 (stableReturn T n (p,s)).2)

/-- Measurability of transfer.
Use measurability of the return projection before disintegration. -/
theorem measurable_transfer (hm : Measurable (uncurry v)) (n : ℕ) :
    Measurable (uncurry (V.stableTransfer n v)) :=
  V.measurable_stableMean (hm.comp (V.return_projection n).measurable)

/-- Transfer contracts the square norm.
This bound has constant one independently of the number of returns. -/
theorem transfer_square (hm : Measurable (uncurry v))
    (hi : Integrable (fun p => uncurry v p ^ 2) (T.ν.prod volume)) (n : ℕ) :
    Integrable (fun p => uncurry (V.stableTransfer n v) p ^ 2) (T.ν.prod volume) ∧
    (∫ p, uncurry (V.stableTransfer n v) p ^ 2 ∂T.ν.prod volume) ≤
      ∫ p, uncurry v p ^ 2 ∂T.ν.prod volume := by
  have hp := V.return_projection n
  obtain ⟨hj,he⟩ := preserved_square hp hi
  obtain ⟨hk,hb⟩ := V.stableMean_square
    (U := fun p s => v (stableReturn T n (p,s)).1.1 (stableReturn T n (p,s)).2)
    (hm.comp hp.measurable) hj
  exact ⟨hk,hb.trans_eq he⟩

/-- Transfer respects equality almost everywhere.
Use the same projection for both input representatives. -/
theorem transfer_congr {w : X → ℝ → ℝ} (he : uncurry v =ᵐ[T.ν.prod volume] uncurry w)
    (n : ℕ) : uncurry (V.stableTransfer n v) =ᵐ[T.ν.prod volume] uncurry (V.stableTransfer n w) :=
  V.stableMean_congr ((V.return_projection n).quasiMeasurePreserving.ae_eq_comp he)

end
end Flows.Framework.YoungStructure.Realization
