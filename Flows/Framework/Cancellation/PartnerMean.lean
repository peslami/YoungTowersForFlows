module

public import Flows.Framework.Cancellation.PartnerSum

/-! # Height estimates for the common average -/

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

variable {F : ((X × X) × (ℕ → ι)) × (ℕ → ι) → ℝ → ℝ}

/-- Common average in the first height coordinate.
Apply the first translation to both profiles and integrate
over the continuing pasts. -/
def commonMean (B : Boxes.Data X (ℕ → ι))
    (F : ((X × X) × (ℕ → ι)) × (ℕ → ι) → ℝ → ℝ)
    (p : (X × X) × (ℕ → ι)) (s : ℝ) :=
  ∫ y, F (p,y) (s + V.returnShift p.1.1 p.2 y) ∂V.pairChoice B p

/-- Joint measurability of the common average.
Pull back the kernel along the projection forgetting height. -/
theorem measurable_commonMean (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (hf : Measurable (uncurry F)) : Measurable (uncurry (V.commonMean B F)) := by
  let f := fun z : (((X × X) × (ℕ → ι)) × ℝ) × (ℕ → ι) =>
    F (z.1.1,z.2) (z.1.2 + V.returnShift z.1.1.1.1 z.1.1.2 z.2)
  have hm : Measurable f := hf.comp
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      ((measurable_snd.comp measurable_fst).add (V.measurable_returnShift.comp
        (((measurable_pairEndpoint false).comp (measurable_fst.comp measurable_fst)).prodMk
          measurable_snd))))
  exact (hm.stronglyMeasurable.integral_kernel_prod_right'
    (κ := (V.pairKernel h).comap (Prod.fst (β := ℝ)) measurable_fst)).measurable

/-- Contraction of the common average.
Use the mass bound by one for each fixed pair before
integrating over the incoming pairs. -/
theorem commonMean_bound [IsFiniteMeasure q]
    (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (hf : Measurable (uncurry F)) (hb : ∀ z, HeightBound (F z) K) (hk : 0 ≤ K) :
    Integrable (fun z => uncurry (V.commonMean B F) z ^ 2) (q.prod volume) ∧
    productHeight q (V.commonMean B F) ≤ productHeight (q.compProd (V.pairKernel h)) F := by
  have hi := (HeightBound.product (m := q.compProd (V.pairKernel h)) hf hb hk).1
  apply heightMass_bound (L := productHeight (q.compProd (V.pairKernel h)) F) (V.measurable_commonMean h hf) (Real.sqrt_nonneg _)
  rw [← heightMass_integral hf hi,Measure.lintegral_compProd (measurable_heightMass hf)]
  apply lintegral_mono
  intro p
  let _ : IsFiniteMeasure (V.pairChoice B p) :=
    ⟨(V.pairChoice_mass h p).trans_lt ENNReal.one_lt_top⟩
  have ht : Measurable (V.returnShift p.1.1 p.2) :=
    V.measurable_returnShift.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
  have hm : Measurable (uncurry (fun y => F (p,y))) :=
    hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have he := heightMass_mean (V.pairChoice_mass h p) (a := 1) zero_le_one
    (μ := V.pairChoice B p) (by simp) hm (fun y => hb _) hk ht
  rw [one_pow,ENNReal.ofReal_one,one_mul] at he
  exact he

/-- Difference from the second translation.
Add this difference to the common gap to restore the
actual translation at the second endpoint. -/
def partnerDelta (U : X × (ℕ → ι) → ℝ → ℝ)
    (z : ((X × X) × (ℕ → ι)) × (ℕ → ι)) (s : ℝ) :=
  U (partnerPoint T z) s - U (partnerPoint T z) (s + V.partnerOffset z)

/-- Averaged partner error.
The joint squared norm is the integral of the offset
energy estimated by the dyadic sum. -/
theorem partner_mean_bound [IsFiniteMeasure q]
    (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (hu : Measurable (uncurry U)) (hb : ∀ z, HeightBound (U z) K) (hk : 0 ≤ K) :
    let F := V.commonMean B (V.partnerDelta U)
    Integrable (fun z => uncurry F z ^ 2) (q.prod volume) ∧
      productHeight q F ≤ Real.sqrt (∫ z, V.partnerEnergy U z ∂q.compProd (V.pairKernel h)) := by
  have hp := measurable_partnerPoint T
  have hm : Measurable (uncurry (V.partnerDelta U)) :=
    (hu.comp ((hp.comp measurable_fst).prodMk measurable_snd)).sub
      (hu.comp ((hp.comp measurable_fst).prodMk
        (measurable_snd.add (V.measurable_partnerOffset.comp measurable_fst))))
  have hh (z) : HeightBound (V.partnerDelta U z) (2*K) :=
    (hb _).energy (hu.comp (measurable_const.prodMk measurable_id)) _
  obtain ⟨hi,he⟩ := V.commonMean_bound (q := q) h hm hh (by positivity)
  refine ⟨hi,he.trans_eq ?_⟩
  rw [productHeight,integral_prod _ (HeightBound.product hm hh (by positivity)).1]
  rfl

end
end Flows.Framework.YoungStructure.Realization
