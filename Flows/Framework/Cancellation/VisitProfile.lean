module

public import Flows.Framework.Cancellation.VisitSumBound

/-! # Applying the weighted visit inequality -/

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


/-- Density form of the squared norm.
Put the weight in the integrand on the common product space. -/
theorem density_square {d : X → ℝ} (hd : Measurable d) (hn : ∀ x, 0 ≤ d x)
    (hi : Integrable (fun z => uncurry W z ^ 2)
      ((V.weightedBase (fun x => ENNReal.ofReal (d x))).prod volume)) :
    let F := fun z : (X × (ℕ → ι)) × ℝ => d z.1.1 * uncurry W z ^ 2
    Integrable F (V.E.m.prod volume) ∧
      productHeight (V.weightedBase (fun x => ENNReal.ofReal (d x))) W ^ 2 =
        ∫ z, F z ∂V.E.m.prod volume := by
  have hm : Measurable (fun z : (X × (ℕ → ι)) × ℝ => ENNReal.ofReal (d z.1.1)) :=
    hd.ennreal_ofReal.comp measurable_fst.fst
  rw [V.weighted_height hd] at hi
  have hj := (integrable_withDensity_iff_integrable_smul' hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi
  refine ⟨by simpa only [ENNReal.toReal_ofReal (hn _),smul_eq_mul] using hj,?_⟩
  rw [productHeight,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    V.weighted_height hd,integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]

/-- Weighted visit inequality for a profile.
Apply the visit inequality at the initial future. The same
profile is used in every integral on the right. -/
theorem visit_profile (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    (hz : MeasurableSet Z) {N : ℕ} (hN : 1 ≤ N)
    (hi : Integrable (fun z => uncurry W z ^ 2) ((V.visitMeasure H ε).prod volume)) :
    let d := fun x => ENNReal.ofReal (H.w ε x)
    productHeight (V.weightedBase (d ∘ T.F^[N])) W ^ 2 ≤
      Real.exp (ε.val*(H.C-H.c*N)) * productHeight (V.visitMeasure H ε) W ^ 2 +
        H.C * ε.val * ∑ i ∈ Finset.range N, productHeight (V.atVisit H ε i) W ^ 2 := by
  intro d
  have hj (i : ℕ) : Integrable (fun z => uncurry W z ^ 2)
      ((V.weightedBase (d ∘ T.F^[i])).prod volume) := by
    have hm := Measure.prod_mono (V.visitMeasure_iterate H ε i) (le_refl (volume : Measure ℝ))
    rw [Measure.prod_smul_left] at hm
    exact (hi.smul_measure ENNReal.ofReal_ne_top).mono_measure hm
  have hn (x) := zero_le_one.trans (H.lower ε x)
  have he := V.density_square (H.measurable ε) hn hi
  have hf := V.density_square ((H.measurable ε).comp (T.strips.invariant.measurable.iterate N))
    (fun x => hn _) (hj N)
  let f := fun (i : ℕ) (z : (X × (ℕ → ι)) × ℝ) =>
    Z.indicator (H.w ε) (T.F^[i] z.1.1) * uncurry W z ^ 2
  have hs (i : ℕ) : Integrable (f i) (V.E.m.prod volume) ∧
      productHeight (V.atVisit H ε i) W ^ 2 = ∫ z, f i z ∂V.E.m.prod volume :=
    V.density_square (((H.measurable ε).indicator hz).comp (T.strips.invariant.measurable.iterate i))
      (fun x => indicator_nonneg (fun x _ => hn x) _)
      ((hj i).mono_measure (Measure.prod_mono (V.atVisit_le H ε i) le_rfl))
  have hp : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  have hx := (he.1.const_mul (Real.exp (ε.val*(H.C-H.c*N))))
  have hy := (integrable_finsetSum (Finset.range N) (fun i _ => (hs i).1)).const_mul (H.C*ε.val)
  have hu := integral_mono_ae hf.1 (hx.add hy) (by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (hp.quasiMeasurePreserving.ae (H.bounds ε N hN))] with z hz'
    simp only [Pi.add_apply,f,← Finset.sum_mul,← mul_assoc,← add_mul,comp_apply]
    exact mul_le_mul_of_nonneg_right hz'.2 (sq_nonneg _))
  simp only [Pi.add_apply] at hu
  rw [integral_add hx hy,integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun i _ => (hs i).1)] at hu
  simp only [fun i => (hs i).2]
  exact hf.2.le.trans (hu.trans_eq (by rw [visitMeasure,he.2]))

variable {δ θ ξ : ℝ}

/-- Bound at the end of a block.
Drop the nonnegative losses from the weighted identity and
apply the visit estimate to the initial difference. -/
theorem visit_end (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ) (hz : MeasurableSet Z)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (n k N : ℕ) {start : ℕ} (hs : start ≤ N) (hN : 1 ≤ N)
    (he : 0 ≤ η) (he' : η ≤ 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hd : 0 < δ) (hd' : δ < 1/2) (hg : Real.exp (H.C*ε.val*N) ≤ 1+δ) :
    let m := V.visitMeasure H ε
    let A := widthEnvelope θ (fun j => V.entryWidth m B v n j η) k
    let W := fun j => V.entryDifference B v n j η t
    (1-δ)*A ≤ productHeight m (W (k+N)) →
    (∀ j, k+start ≤ j → j ≤ k+N → productHeight (m.restrict (Z ×ˢ univ)) (W j) ≤ ξ*A) →
    productHeight m (W (k+N)) ^ 2 ≤
      (Real.exp (ε.val*(H.C-H.c*N)) + H.C*ε.val*(2*start+N*(ξ^2+5*δ)))*A^2 := by
  intro m A W hy hx
  have ht₀ := ht.1
  have hp := H.upper_pos
  have hε := ε.property.1
  let d := fun x => ENNReal.ofReal (H.w ε x)
  let _ : IsFiniteMeasure (V.weightedBase d) := V.visitMeasure_finite H ε
  have hinit : productHeight m (W k) ≤ A :=
    ((V.entryWidth_bounds (m := m) h hv hc ha he he' n k).2 t ht).2.trans
      (widthEnvelope_self θ (fun j => V.entryWidth m B v n j η) k)
  obtain ⟨hm,hb⟩ := V.entryDifference_bounds h hv n k η ht₀
  have hi := (HeightBound.product (m := m) hm hb (by positivity)).1
  have hsum := V.visit_sum_bound h H ε hz hv hc ha n k N hs he he' ht hd hd' hg hy hx
  have hu : productHeight m (W (k+N))^2 ≤ productHeight (V.weightedBase (d ∘ T.F^[N])) (W k)^2 := by
    refine le_trans ?_ (V.entry_losses h hv hc ha n k N η ht₀ (H.measurable ε)
      (fun x => zero_le_one.trans (H.lower ε x))).symm.le
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine hu.trans ((V.visit_profile H ε hz hN hi).trans ?_)
  rw [add_mul,mul_assoc (H.C*ε.val)]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hinit 2)
    (Real.exp_pos _).le) (mul_le_mul_of_nonneg_left hsum (by positivity))

end
end Flows.Framework.YoungStructure.Realization
