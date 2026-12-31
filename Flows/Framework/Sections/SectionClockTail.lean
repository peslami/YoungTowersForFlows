module

public import Flows.Framework.Sections.SectionVisits
public import ErgodicTheory.Suspension.SectionMeasuredTail

/-! # Long return words and the aligned clock -/

@[expose] public section
open Set Function MeasureTheory Real
open scoped Classical
noncomputable section
namespace Flows.Framework
variable {S X Y : Type*} [MeasurableSpace S]

namespace SectionAgreement
variable {A : SectionAgreement S}

namespace Product
variable {D : A.Product X Y} {f : S → S} {n : ℕ}
    {x z u w : X} {y v y' v' : Y}
variable [MeasurableSpace X] [MeasurableSpace Y] {i : ℕ × ℕ}
    {μ : Measure S} {ν : Measure X} {m : Measure Y}
open Filter Topology
open scoped ENNReal
variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    {M : Type*} [MeasurableSpace M] {ψ : BorelFlow M} {P : SectionMap ψ S}
namespace Kept
variable (k : D.Kept P.f ν) (h : D.Equivalent μ ν m)
variable {a c K L : ℝ}

/-- Upper bound for the aligned clock. The two
changes of origin cost at most twice the alignment bound. -/
theorem clock_upper (H : Alignment (k.chart h).rectangle)
    (hb : ∀ s, P.τ s ≤ L) (x : ν.support) :
    H.timeS x ≤ 2*H.K + L*(k.chart h).n x := by
  have ht : (k.chart h).rectangle.t (x,H.y₀) ≤ L*(k.chart h).n x := by
    change Tower.elapsed P.f P.τ ((k.chart h).n x) _ ≤ _
    rw [Tower.elapsed_eq]
    refine (Finset.sum_le_sum (fun j _ => hb _)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]
  have ha (p) : |H.A p| ≤ H.K := H.stable_bound _ _ _
  unfold Alignment.timeS RectangleReturn.adjusted
  linarith only [ht,(abs_le.mp (ha ((k.chart h).rectangle.R (x,H.y₀)))).2,
    (abs_le.mp (ha (x,H.y₀))).1]

/-- Long first words. The omitted visits are tested in
the original rectangle before restriction to the support. -/
theorem long_word (hs : MeasurePreserving P.f μ μ)
    (hv : SectionVisits P.f μ (range D.point) a c K) (ha : 0 < a)
    (hn : 1 ≤ n) :
    μ.restrict (range (k.chart h).point) {p | n < (k.chart h).steps p} ≤
      ENNReal.ofReal (K*exp (-c*n)) := by
  refine le_trans ?_ (hv.delayed ha hs h.chart.measurableSet_range hn)
  refine le_trans (measure_mono_ae ?_) (Measure.restrict_le_self (s := range (k.chart h).point) _)
  filter_upwards [k.section_cover h,ae_restrict_mem h.embedding.measurableSet_range]
    with p he hp
  obtain ⟨⟨x,y⟩,rfl⟩ := hp
  rw [(k.chart h).left] at he
  obtain ⟨i,hx⟩ := he
  intro hm j hj hj'
  change n < (k.chart h).n ((k.chart h).coords ((k.chart h).point (x,y))).1 at hm
  rw [(k.chart h).left,(k.chart h).constant i x hx] at hm
  obtain ⟨z,rfl⟩ := hx
  exact (not_le_of_gt ((Nat.succ_le_of_lt hj).trans_lt hm))
    (((k.word i).first z y).2 ⟨Nat.succ_pos _,hj'⟩)

/-- Exponential integral of the aligned clock. The
return chart is normalized by its original section mass. -/
theorem exponential [IsFiniteMeasure μ] (hs : MeasurePreserving P.f μ μ)
    (hp : μ (range D.point) ≠ 0)
    (hv : SectionVisits P.f μ (range D.point) a c K) (ha : 0 < a)
    (hc : 0 < c) (hK : 0 ≤ K) (hL : 0 < L) (hb : ∀ s, P.τ s ≤ L)
    (H : Alignment (k.chart h).rectangle) :
    ∃ r > 0, Integrable (fun x => exp (r * H.timeS x)) ((k.chart h).normalized μ).fst := by
  have hp' : μ (range (k.chart h).point) ≠ 0 := by rwa [k.mass_chart h]
  let _ : IsFiniteMeasure ((k.chart h).normalized μ) :=
    ⟨by rw [(k.chart h).normalized_mass hp']; exact ENNReal.one_lt_top⟩
  refine SectionVisits.roof_integral H.clocks.1 (A := 2*H.K)
    (B := ((μ (range (k.chart h).point))⁻¹).toReal*K) hL hc ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hm : MeasurableSet {x | 2*H.K + L*n < H.timeS x} :=
    measurableSet_lt measurable_const H.clocks.1
  rw [Measure.real,Measure.fst_apply hm,ReturnChart.normalized,smul_apply,
    smul_eq_mul,Measure.map_apply (k.chart h).inverse (measurable_fst hm),ENNReal.toReal_mul,
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  rw [← ENNReal.toReal_ofReal (show 0 ≤ K*exp (-c*n) by positivity)]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono ?_).trans (k.long_word h hs hv ha hn))
  intro p hh
  change 2*H.K + L*n < H.timeS ((k.chart h).coords p).1 at hh
  have ht := hh.trans_le (k.clock_upper h H hb _)
  exact Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ hL).mp (lt_of_add_lt_add_left ht))

end Kept
end Product
end SectionAgreement
end Flows.Framework
