module

public import Flows.Framework.Cancellation.NearLoss

/-! # Transporting recent losses to the endpoints of a pair -/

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
variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω}
    {p : Ω → (X × X) × (ℕ → ι)} {Λ : Ω → ℝ}
    {η β t γ₁ : ℝ}

open Boxes
variable {G : Boxes.Data X Y} {b ρ σ A : ℝ} {k : ℕ}
    {q : Measure ((X × X) × (ℕ → ι))}

variable {m : Measure (X × (ℕ → ι))}

omit [MetricSpace X] in
/-- Pullback with a height translation.
A shift depending on the source point preserves the height
integral. Domination enters only through the base measure. -/
theorem height_pullback {g : Ω → X × (ℕ → ι)} (hg : Measurable g)
    {τ : Ω → ℝ} (ht : Measurable τ) (hl : 0 ≤ L)
    (hn : π₀.map g ≤ ENNReal.ofReal L • m)
    (hm : Measurable (uncurry U)) (hi : Integrable (fun z => uncurry U z ^ 2) (m.prod volume)) :
    let F := fun x s => U (g x) (s+τ x)
    Integrable (fun z => uncurry F z ^ 2) (π₀.prod volume) ∧
      productHeight π₀ F ≤ Real.sqrt L * productHeight m U := by
  intro F
  have hf : Measurable (uncurry F) :=
    hm.comp ((hg.comp measurable_fst).prodMk (measurable_snd.add (ht.comp measurable_fst)))
  have hu : 0 ≤ productHeight m U := Real.sqrt_nonneg _
  apply heightMass_bound hf (by positivity)
  have hx := lintegral_mono' hn (le_refl (fun z => heightMass (U z)))
  rw [lintegral_map (measurable_heightMass hm) hg,lintegral_smul_measure,smul_eq_mul,
    heightMass_integral hm hi] at hx
  rw [mul_pow,Real.sq_sqrt hl,ENNReal.ofReal_mul hl]
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) hx
  exact lintegral_add_right_eq_self (fun s => ENNReal.ofReal (U (g x) s ^ 2)) (τ x)

/-- Endpoint domination after plain returns.
Before any averaging, each inverse step costs one visit
growth factor at either endpoint. -/
theorem plain_endpoint (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    {g : Ω → X × (ℕ → ι)} (hg : Measurable g) (hl : 0 ≤ L)
    (hn : π₀.map g ≤ ENNReal.ofReal L • V.visitMeasure H ε) (e : ℕ) :
    π₀.map ((backward T.B)^[e] ∘ g) ≤
      ENNReal.ofReal (L * Real.exp (H.C*ε.val*e)) • V.visitMeasure H ε := by
  induction e with
  | zero => simpa
  | succ e ih =>
    have hx := V.visit_backward H ε ih
    rw [Measure.map_map V.E.inverse_preserves.measurable
      ((V.E.inverse_preserves.iterate e).measurable.comp hg),
      ← ENNReal.ofReal_mul (by positivity),mul_assoc,← Real.exp_add] at hx
    rw [iterate_succ',comp_assoc,Nat.cast_succ,mul_add,mul_one]
    exact hx

/-- Cost of a transported difference.
Apply the triangle inequality to the two endpoint terms.
No comparison of a joint density with a product is needed. -/
theorem plain_gap (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    (hp : Measurable p) (hl : 0 ≤ L)
    (hn : ∀ j, π₀.map (pairEndpoint j ∘ p) ≤ ENNReal.ofReal L • V.visitMeasure H ε)
    (hm : Measurable (uncurry U))
    (hi : Integrable (fun z => uncurry U z ^ 2) ((V.visitMeasure H ε).prod volume))
    (e : ℕ) :
    productHeight π₀ (pairGap (V.transported U e) ∘ p) ≤
      2 * Real.sqrt (L * Real.exp (H.C*ε.val*e)) * productHeight (V.visitMeasure H ε) U := by
  let F := fun j => V.transported U e ∘ pairEndpoint j ∘ p
  have hf (j) : Measurable (uncurry (F j)) :=
    (V.measurable_transport hm e).comp
      (((measurable_pairEndpoint j).comp (hp.comp measurable_fst)).prodMk measurable_snd)
  have ht : Measurable (fun z => elapsed tail V.previousTime e (p z).2) :=
    (measurable_elapsed measurable_tail V.measurable_previousTime e).comp hp.snd
  have he (j) := height_pullback
    ((V.E.inverse_preserves.iterate e).measurable.comp ((measurable_pairEndpoint j).comp hp))
    ht (by positivity) (V.plain_endpoint H ε ((measurable_pairEndpoint j).comp hp) hl (hn j) e) hm hi
  have hx : productHeight π₀ (pairGap (V.transported U e) ∘ p) ≤
      productHeight π₀ (F false) + productHeight π₀ (F true) := by
    rw [productHeight_lp (measurable_pairGap (V.measurable_transport hm e) hp),
      productHeight_lp (hf false),productHeight_lp (hf true)]
    exact lpNorm_sub_le (g := uncurry (F true))
      ((memLp_two_iff_integrable_sq (hf false).aestronglyMeasurable).mpr (he false).1) (by norm_num)
  refine hx.trans ((add_le_add (he false).2 (he true).2).trans_eq ?_)
  ring

end
end Flows.Framework.YoungStructure.Realization
