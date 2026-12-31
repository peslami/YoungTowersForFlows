import Flows.Billiards3D.Collision.Projected
import Flows.Billiards3D.Visits.VisitLower

/-! # VisitSection -/

open Billiard3D MeasureTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Projected
open Motion Visits
variable {T : Table} {P : Params} {w : WParams} {B C θ : ℝ} {N : ℕ}
    {hT : T.FiniteHorizon} {f : ℝ → Phase T → ℝ}
    (e : Projected hT P w B N C θ f)
include e

/-- The section map agrees with the orbit and preserves
the section measure. -/
theorem invariant (A : Set (Phase T)) (ha : MeasurableSet A) :
    flat (periodic hT) (sectionMap hT P ⁻¹' A) = flat (periodic hT) A := by
  rw [← flat_nextPoint hT ha]
  apply measure_congr
  filter_upwards [regular_full hT] with p hp
  obtain ⟨u,rfl⟩ := hp
  rw [mem_preimage,mem_preimage,e.step,(return_orbit hT u 0).1]

/-- Average. -/
theorem average {g : Phase T → ℝ} {a : ℝ} (h : Bound (sectionClass hT P w B N) g a) :
    (∫ p, g p ∂flat (periodic hT)) ≤ a := by
  obtain ⟨Z,mZ,lam,m,α,_,_,hm,hi,he,hα,_,hd⟩ := e.source
  have hb (p) : |g p| ≤ 1 := by rw [abs_of_nonneg (h.range p).1]; exact (h.range p).2
  obtain ⟨hi',he'⟩ := hd g 1 h.meas hb
  rw [he']
  refine (integral_mono hi' (hi.mul_const a) fun z =>
    mul_le_mul_of_nonneg_left (h.integral _ (hα z)) (hm z).le).trans ?_
  rw [integral_mul_const,he,one_mul]

/-- The normalization and the next class membership both
hold at every allowed gap. -/
theorem recovery_step {g : Phase T → ℝ} {H ε a : ℝ} (hm : Measurable g)
    (hh : 1 ≤ H) (hp : 0 < ε) (ha : 0 ≤ a)
    (hb : ∀ p, g p ∈ Icc ε 1)
    (hl : ∀ p ∈ surface (periodic hT), ∀ q ∈ surface (periodic hT),
      |g p - g q| ≤ H * dist p q)
    (hg : ∀ ν ∈ sectionClass hT P w B N, (∫ x, g x ∂ν) ≤ a)
    (m : ℕ) (ht : C * (1 + log H + log ε⁻¹) ≤ m) :
    Step (sectionClass hT P w B N) (sectionMap hT P) g m a := by
  have hb' (p) : g p ∈ Icc (0:ℝ) 1 := ⟨hp.le.trans (hb p).1,(hb p).2⟩
  refine ⟨⟨hm,hb',ha,hg⟩,?_,fun ν hn => e.recover ν hn g H ε hh hp (fun x _ => hb x) hl m ht⟩
  intro ν hn
  have hu := (e.unit ν hn).1
  have : IsFiniteMeasure ν := ⟨by rw [hu]; simp⟩
  have hi : Integrable g ν := Integrable.of_bound hm.aestronglyMeasurable 1 <|
    Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb' x).1]
      exact (hb x).2
  have he := integral_mono (integrable_const (μ := ν) ε) hi (fun x => (hb x).1)
  rw [integral_const,Measure.real,hu,ENNReal.toReal_one,one_smul] at he
  exact hp.trans_le he

/-- Unweighted. -/
theorem unweighted :
    ∀ᶠ m : ℕ in atTop, ∀ ν ∈ sectionClass hT P w B N, ν.map (sectionMap hT P)^[m] ∈
      sectionClass hT P w B N := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with m hm ν hn
  have h := e.recover ν hn (fun _ => 1) 1 1 le_rfl one_pos (fun _ _ => ⟨le_rfl,le_rfl⟩)
    (fun _ _ _ _ => by simp) m (by simpa using hm)
  have h' : sectionWeight ν (fun _ => 1) = ν := by
    rw [sectionWeight,integral_const,Measure.real,(e.unit ν hn).1,ENNReal.toReal_one,
      one_smul,inv_one,ENNReal.ofReal_one,one_smul]
    simpa only [Pi.one_def] using (withDensity_one (μ := ν))
  rw [h'] at h
  exact h

end Flows.Billiards3D.Section.Projected
