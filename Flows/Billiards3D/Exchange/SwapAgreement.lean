import Flows.Billiards3D.Exchange.SwapChart

/-! # The invariant agreement sets and both measure inequalities -/

open Set Billiard3D Real MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section

/-- Two inequalities on every invariant subset.
The first inequality before restriction uses the whole target measure. -/
theorem restrict_exchange {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure ((X × Y) × (X × Y))} {K : ℝ≥0∞} {E A : Set ((X × Y) × (X × Y))}
    (h : (μ.restrict E).map exchange ≤ K • μ)
    (hs : A ⊆ E) (ha : exchange ⁻¹' A = A) :
    (μ.restrict A).map exchange ≤ K • μ.restrict A ∧
      μ.restrict A ≤ K • (μ.restrict A).map exchange := by
  let e : ((X × Y) × (X × Y)) ≃ᵐ ((X × Y) × (X × Y)) :=
    ⟨⟨exchange,exchange,exchange_twice,exchange_twice⟩,exchange_measurable,exchange_measurable⟩
  have he : MeasurableEmbedding (exchange (X := X) (Y := Y)) := e.measurableEmbedding
  have hb := Measure.restrict_mono_measure h A
  rw [he.restrict_map,ha,Measure.restrict_restrict_of_subset hs,Measure.restrict_smul] at hb
  have hr := Measure.map_mono hb exchange_measurable
  rw [Measure.map_map exchange_measurable exchange_measurable,exchange_twice.comp_self,
    Measure.map_id,Measure.map_smul K exchange_measurable.aemeasurable] at hr
  exact ⟨hb,hr⟩

namespace Coded
open Orbit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam B c : ℝ} {n₀ N : ℕ}
    (d : Coded S z β n₀ N C lam)

/-- Future agreement through index m. -/
def forwardPairs (m : ℕ) := {p : d.block.Domain × d.block.Domain |
  Agree (d.block.orbitAt p.1) (d.block.orbitAt p.2) (Icc 0 m)}

/-- Symbol. -/
def symbol (i : ℕ) (p : d.block.Domain) : Polygon.Label T :=
  (show futures z β n₀ N from p.1).val i

/-- Forward pairs iff. -/
theorem forwardPairs_iff (m : ℕ) (p q : d.block.Domain) :
    (p,q) ∈ d.forwardPairs m ↔ ∀ i : ℕ, i ≤ m → d.symbol i p = d.symbol i q := by
  obtain ⟨a,ha,hp⟩ := d.exists_word p
  obtain ⟨b,hb,hq⟩ := d.exists_word q
  have h₁ := hp.mono (subset_univ (Icc (0:ℤ) m))
  have h₂ := hq.mono (subset_univ (Icc (0:ℤ) m))
  have he : ∀ i, d.symbol i p = a.val i := by rw [← ha]; intro i; rfl
  have hf : ∀ i, d.symbol i q = b.val i := by rw [← hb]; intro i; rfl
  constructor
  · intro h i hi
    have ht := (decode_canonical a).literal (decode_canonical b) (by simp)
      (h₁.symm.trans (Agree.trans h h₂))
    rw [decode_ball,decode_ball] at ht
    rw [he,hf]
    exact ht (show (i:ℤ) ∈ Icc 0 (m:ℤ) by rw [mem_Icc]; omega)
  intro h
  refine h₁.trans (Agree.trans (Polygon.literal_agreement ?_) h₂.symm)
  rintro i ⟨hi,hj⟩
  have ht := h i.toNat (by omega)
  rw [he,hf,Int.toNat_of_nonneg hi] at ht
  rwa [decode_ball,decode_ball]

/-- Forward pairs invariant. -/
theorem forwardPairs_invariant (m : ℕ) : exchange ⁻¹' d.forwardPairs m = d.forwardPairs m := by
  ext ⟨p,q⟩
  rw [mem_preimage,exchange,d.forwardPairs_iff,d.forwardPairs_iff]
  exact ⟨fun h i hi => (h i hi).symm,fun h i hi => (h i hi).symm⟩

/-- Symbol measurable. -/
theorem symbol_measurable (i : ℕ) : Measurable (d.symbol i) := by
  let : MeasurableSpace (futures z β n₀ N) := borel _
  have : BorelSpace (futures z β n₀ N) := ⟨rfl⟩
  have h : Measurable (fun x : futures z β n₀ N => x.val i) :=
    ((continuous_apply i).comp continuous_subtype_val).measurable
  exact h.comp (measurable_fst (β := d.block.J))

/-- Forward pairs measurable. -/
theorem forwardPairs_measurable (m : ℕ) : MeasurableSet (d.forwardPairs m) := by
  have he : d.forwardPairs m = ⋂ i : ℕ, ⋂ _ : i ≤ m,
      {p : d.block.Domain × d.block.Domain | d.symbol i p.1 = d.symbol i p.2} := by
    ext ⟨p,q⟩
    simp only [d.forwardPairs_iff,mem_iInter,mem_ofPred_eq]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun ((d.symbol_measurable i).comp measurable_fst)
      ((d.symbol_measurable i).comp measurable_snd)

/-- Forward pairs zero. -/
theorem forwardPairs_zero : d.forwardPairs 0 = univ := by
  apply eq_univ_of_forall
  rintro ⟨p,q⟩
  have ha := (d.inQ p).1.trans (d.inQ q).1.symm
  exact ha.mono (Icc_subset_Icc (by omega) (by omega))

/-- The exchange bounds of the exchange estimate.
The measure is the unnormalized restriction in the coordinates of the rectangle. -/
structure ExchangeBounds (B c : ℝ) : Prop where
  upper : let μ := d.block.sectionMeasure.prod d.block.sectionMeasure
          μ.map exchange ≤ ENNReal.ofReal (1+B) • μ
  forward : ∀ m : ℕ, let μ := d.block.sectionMeasure.prod d.block.sectionMeasure
    (μ.restrict (d.forwardPairs m)).map exchange ≤
      ENNReal.ofReal (1+B*exp (-c*m)) • μ.restrict (d.forwardPairs m)
  density : ∀ m : ℕ, ∀ A : Set (d.block.Domain × d.block.Domain),
    exchange ⁻¹' A = A → A ⊆ d.forwardPairs m →
    let ν := (d.block.sectionMeasure.prod d.block.sectionMeasure).restrict A
    ∃ H : d.block.Domain × d.block.Domain → ℝ, Measurable H ∧
      (∀ p, |H p - 1| ≤ B*exp (-c*m)) ∧
      ν.map exchange = ν.withDensity (fun p => ENNReal.ofReal (H p))

/-- For Lemma 20.4. The same density estimate under two-sided agreement. -/
theorem ExchangeBounds.symmetric {d : Coded S z β n₀ N C lam}
    (h : d.ExchangeBounds B c) (m : ℕ) {A : Set (d.block.Domain × d.block.Domain)}
    (he : exchange ⁻¹' A = A)
    (ha : ∀ p ∈ A, Agree (d.block.orbitAt p.1) (d.block.orbitAt p.2) (Icc (-(m:ℤ)) m)) :
    let ν := (d.block.sectionMeasure.prod d.block.sectionMeasure).restrict A
    ∃ H : d.block.Domain × d.block.Domain → ℝ, Measurable H ∧
      (∀ p, |H p - 1| ≤ B*exp (-c*m)) ∧
      ν.map exchange = ν.withDensity (fun p => ENNReal.ofReal (H p)) :=
  h.density m A he (fun p hp => (ha p hp).mono (Icc_subset_Icc (by omega) le_rfl))

/-- The global bound and density representatives.
No regularity of the invariant subset is needed. -/
theorem exchange_bounds (hb : 0 < B)
    (h : ∀ m : ℕ, let μ := d.block.sectionMeasure.prod d.block.sectionMeasure
      (μ.restrict (d.forwardPairs m)).map exchange ≤ ENNReal.ofReal (1+B*exp (-c*m)) • μ) :
    d.ExchangeBounds B c := by
  refine ⟨?_,fun m => (restrict_exchange (h m) subset_rfl (d.forwardPairs_invariant m)).1,?_⟩
  · simpa only [d.forwardPairs_zero,Measure.restrict_univ,Nat.cast_zero,mul_zero,
      exp_zero,mul_one] using h 0
  intro m A he ha ν
  obtain ⟨hu,hl⟩ := restrict_exchange (h m) ha he
  have := d.block.sectionMeasure_finite d.horizon
  have hp : 0 ≤ B*exp (-c*m) := by positivity
  obtain ⟨H,hH,hh,hν⟩ := bounded_density (le_add_of_nonneg_right hp) hu hl
  refine ⟨H,hH,fun p => abs_le.mpr ⟨?_,by linarith [(hh p).2]⟩,hν⟩
  have ht : 1 - B*exp (-c*m) ≤ (1+B*exp (-c*m))⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (B*exp (-c*m))]
  linarith [(hh p).1]

/-- Exchange for cylinders from the finite coordinate formulas. -/
theorem chart_exchange (hT : T.FiniteHorizon) (S : Projection T M) (D : Control T)
    (hp : PairRates T C lam)
    (hr : ∀ᵐ x ∂T.mu, x ∈ Curvature.realized T)
    (F : ∀ n : ℕ, 0 < n → ∀ a : Polygon.Word T, Polygon.EndFormula a n)
    (hb : 0 < β) (h₁ : 24*β ≤ lam) (h₂ : 3*β ≤ Polygon.rate D) (n₀ : ℕ) :
    ∃ (K : ℕ) (B c : ℝ), 0 < B ∧ 0 < c ∧ ∀ N : ℕ, K ≤ N → ∀ z : Orbit T,
      ∀ d : Coded S z β n₀ N C lam, d.ExchangeBounds B c := by
  obtain ⟨K,B,c,hB,hc,h⟩ := chart_bound hT S D hp hr F hb h₁ h₂ n₀
  exact ⟨K,B,c,hB,hc,fun N hN z d => d.exchange_bounds hB
    (fun m => h N hN z d m _ (d.forwardPairs_measurable m) (fun _ ha => ha))⟩

end Coded
end Flows.Billiards3D.Section
