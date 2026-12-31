import Flows.Billiards3D.Exchange.SwapTest

/-! # Upper measure comparison on the tested cylinder -/

open Set Billiard3D Real MeasureTheory Metric
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Orbit Polygon Curvature

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam B c : ℝ} {n₀ N m : ℕ}
    (d : Coded S z β n₀ N C lam)

/-- Middle pair. -/
theorem middle_pair (hr : ∀ᵐ x ∂T.mu, x ∈ realized T)
    (A : Set (d.block.Domain × d.block.Domain)) :
    ∀ᵐ p ∂(T.muFlat (offset T)).prod (T.muFlat (offset T)),
      p ∈ Prod.map S.project S.project ⁻¹' (d.block.points '' A) →
        overBall (z.ball 0) p.1 ∧ overBall (z.ball 0) p.2 := by
  have := Table.isProbabilityMeasure_muFlat (offset_separation d.horizon)
    (offset_lt d.horizon) d.horizon
  have h := projected_lift d.horizon S hr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with p hp hq
  rintro ⟨a,_,ha⟩
  have hl (u : d.block.Domain) : ∃ w : Orbit T, Canonical z β n₀ N w ∧
      w.point S 0 = d.block.point u :=
    (canonical_iff d.horizon).mp (d.block.chart u).property
  obtain ⟨w,hw,he⟩ := hl a.1
  obtain ⟨u,hu,hf⟩ := hl a.2
  exact ⟨⟨w,hw.ball,hp w ((congrArg Prod.fst ha).symm.trans he.symm)⟩,
    ⟨u,hu.ball,hq u ((congrArg Prod.snd ha).symm.trans hf.symm)⟩⟩

/-- Upper comparison before restricting the target.
The finite radius can depend on the test accuracy and on the agreement length. -/
theorem chart_upper
    (hr : ∀ᵐ x ∂T.mu, x ∈ realized T)
    (F : ∀ n : ℕ, 0 < n → ∀ a : Word T, EndFormula a n)
    (hc : ∀ n : ℕ, 0 < n → ∀ w u : Orbit T, Canonical z β n₀ N w →
      Canonical z β n₀ N u → ∃ p, Crossed (some n) w u p)
    (hb : ∀ n : ℕ, max N m ≤ n → ∀ w u x y : Orbit T, Canonical z β n₀ N w →
      Canonical z β n₀ N u → Agree w u (Icc 0 m) → Swapped w u n x → Swapped u w n y →
      endDensity w n * endDensity u n ≤ (1+B*exp (-c*m)) * (endDensity x n * endDensity y n))
    {E : Set (d.block.Domain × d.block.Domain)} (he : MeasurableSet E)
    (hE : ∀ p ∈ E, Agree (d.block.orbitAt p.1) (d.block.orbitAt p.2) (Icc 0 m)) :
    let μ := d.block.sectionMeasure.prod d.block.sectionMeasure
    (μ.restrict E).map Section.exchange ≤ ENNReal.ofReal (1+B*exp (-c*m)) • μ := by
  intro μ
  have := model_countable S
  have := Table.isProbabilityMeasure_muFlat (offset_separation d.horizon)
    (offset_lt d.horizon) d.horizon
  have := d.block.sectionMeasure_finite d.horizon
  apply d.block.in_chart d.horizon
  intro s hs ε hε
  obtain ⟨L,hL⟩ := swapped_close d.horizon S d.rates hε
  let n := max (max N m) (L+1)
  have hn : 0 < n := by unfold n; omega
  have ht := exchange_measurable (d.block.points_embed.measurable hs.measurableSet)
  have hu := d.block.points_embed.measurableSet_image' (ht.inter he)
  have hv : MeasurableSet (thickening ε s) := isOpen_thickening.measurableSet
  have hm := S.borel.prodMap S.borel
  unfold μ
  rw [Measure.map_apply exchange_measurable (d.block.points_embed.measurable hs.measurableSet),
    Measure.restrict_apply ht,d.block.paired_image d.horizon,flat,
    Measure.map_prod_map _ _ S.borel S.borel,Measure.map_apply hm hu,Measure.map_apply hm hv]
  exact sum_words d.horizon hn (F n hn) (hm hu) (hm hv)
    (d.middle_pair hr _) (d.word_test (hc n hn) (hb n (le_max_left _ _))
      (hL n (by unfold n; omega)) hE s)

/-- Uniform upper estimates.
For each fixed exponent and initial clearance parameter the same constants
apply to all sufficiently long tested cylinders. -/
theorem chart_bound (hT : T.FiniteHorizon) (S : Projection T M) (D : Control T)
    (hp : PairRates T C lam)
    (hr : ∀ᵐ x ∂T.mu, x ∈ realized T)
    (F : ∀ n : ℕ, 0 < n → ∀ a : Word T, EndFormula a n)
    (hb : 0 < β) (h₁ : 24*β ≤ lam) (h₂ : 3*β ≤ Polygon.rate D) (n₀ : ℕ) :
    ∃ (K : ℕ) (B c : ℝ), 0 < B ∧ 0 < c ∧ ∀ N : ℕ, K ≤ N → ∀ z : Orbit T,
      ∀ d : Coded S z β n₀ N C lam, ∀ m : ℕ, ∀ E : Set (d.block.Domain × d.block.Domain),
      MeasurableSet E →
      (∀ p ∈ E, Agree (d.block.orbitAt p.1) (d.block.orbitAt p.2) (Icc 0 m)) →
      let μ := d.block.sectionMeasure.prod d.block.sectionMeasure
      (μ.restrict E).map Section.exchange ≤ ENNReal.ofReal (1+B*exp (-c*m)) • μ := by
  obtain ⟨K,B,c,hB,hc,h⟩ := density_bound hT D hp hb.le h₁ n₀
  obtain ⟨L,hL⟩ := exchanged S hT D hp hb h₂ n₀
  refine ⟨max K L,B,c,hB,hc,?_⟩
  intro N hN z d m E he hE
  exact d.chart_upper hr F (fun n hn => hL N n (le_of_max_le_right hN) hn z)
    (fun n hn => h N n m (le_of_max_le_left hN) hn z) he hE

end Flows.Billiards3D.Section.Coded
