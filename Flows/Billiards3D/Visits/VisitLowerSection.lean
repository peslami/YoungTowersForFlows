import Flows.Billiards3D.Visits.VisitSection

/-! # VisitLowerSection -/

open Billiard3D MeasureTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Projected
open Motion Visits
variable {T : Table} {P : Params} {w : WParams} {B C θ : ℝ} {N : ℕ}
    {hT : T.FiniteHorizon} {f : ℝ → Phase T → ℝ}
    (e : Projected hT P w B N C θ f)
include e


/-- The lower visit estimate for a Borel representative
of a section test, with the universal factor of Lemma 20.6(ii). -/
theorem visits_meas {ψ : Phase T → ℝ} {L : ℝ} (hL : 1 ≤ L)
    (hm : Measurable ψ) (hb : ∀ x, ψ x ∈ Icc (0:ℝ) 1)
    (hl : ∀ x ∈ surface (periodic hT), ∀ y ∈ surface (periodic hT),
      |ψ x - ψ y| ≤ L * dist x y)
    (hp : 0 < ∫ x, ψ x ∂flat (periodic hT)) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ n : ℕ,
      flat (periodic hT) {x | (∑ j ∈ Finset.range n, ψ ((sectionMap hT P)^[j] x)) <
        fraction*n*(∫ y, ψ y ∂flat (periodic hT))} ≤ ENNReal.ofReal (A * exp (-c*n)) := by
  let g := fun x => exp (-ψ x)
  have hg : Measurable g := hm.neg.exp
  have hg' (x) : g x ∈ Icc (exp (-1)) 1 :=
    ⟨exp_le_exp.mpr (neg_le_neg (hb x).2),exp_le_one_iff.mpr (neg_nonpos.mpr (hb x).1)⟩
  have hgl (x) (hx : x ∈ surface (periodic hT)) (y) (hy : y ∈ surface (periodic hT)) :
      |g x-g y| ≤ L * dist x y :=
    (exp_lip (hb x).1 (hb y).1).trans (hl _ hx _ hy)
  have hu := flat_one hT (periodic hT)
  have : IsFiniteMeasure (flat (periodic hT)) := ⟨by rw [hu]; simp⟩
  refine Visits.lower hu (fun ν hn => (e.unit ν hn).1) (fun _ _ => e.average)
    (sectionMap_meas hT P) e.invariant hm hb hp ?_ e.unweighted ?_
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (C * (1 + log L + log (exp (-1))⁻¹)))] with m h
    refine e.recovery_step hg hL (exp_pos _) zero_le_one hg' hgl ?_ m h
    intro ν hν
    have hv := (e.unit ν hν).1
    have : IsFiniteMeasure ν := ⟨by rw [hv]; simp⟩
    have hi : Integrable g ν := Integrable.of_bound hg.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_pos (show 0 < g x from exp_pos _)]
        exact (hg' x).2)
    have hh := integral_mono hi (integrable_const 1) (fun x => (hg' x).2)
    rwa [integral_const,Measure.real,hv,ENNReal.toReal_one,one_smul] at hh
  intro ε hε
  have ht : Tendsto (fun n : ℕ => C * θ^n * L) atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one e.rate.1.le e.rate.2).const_mul C).mul_const L
  have htest : Motion.Test hT P g L := by
    refine ⟨by linarith,fun x _ => ?_,?_⟩
    · rw [abs_of_pos (show 0 < g x from exp_pos _)]
      exact (hg' x).2.trans hL
    rw [e.section_eq]
    exact hgl
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn ν hν
  have hd := e.decay _ hν _ _ htest n
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (hd.trans (le_of_lt hn)))

/-- Both maps return the regular orbit to the same section point. -/
theorem iterates (u : Orbit T) (j : ℕ) :
    (sectionMap hT P)^[j] (u.point (periodic hT) 0) = u.point (periodic hT) j ∧
    (nextPoint hT)^[j] (u.point (periodic hT) 0) = u.point (periodic hT) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [Function.iterate_succ_apply',ih.1,ih.2,e.step,(return_orbit hT u _).1,
      Nat.cast_succ,and_self]

end Flows.Billiards3D.Section.Projected

namespace Flows.Billiards3D.Section
open Motion Visits

/-- Lower bound for visits. The values outside the section need no regularity. -/
theorem lower_visits {T : Table} (hT : T.FiniteHorizon) (hm : T.Mixing)
    {ψ : Phase T → ℝ} {L : NNReal} (hl : LipschitzOnWith L ψ (surface (periodic hT)))
    (hb : ∀ x ∈ surface (periodic hT), ψ x ∈ Icc (0:ℝ) 1)
    (hp : 0 < ∫ x, ψ x ∂flat (periodic hT)) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ n : ℕ,
      flat (periodic hT) {x | (∑ j ∈ Finset.range n, ψ ((nextPoint hT)^[j] x)) <
        fraction*n*(∫ y, ψ y ∂flat (periodic hT))} ≤ ENNReal.ofReal (A * exp (-c*n)) := by
  obtain ⟨P,w,B,N,C,θ,f,_,e⟩ := projected_estimates hT hm (γ := 1/8) (by norm_num) (by norm_num)
  obtain ⟨g,hg,he⟩ := hl.extend_real
  let φ : Phase T → ℝ := fun x => max 0 (min 1 (g x))
  have hφ : Measurable φ := (measurable_const.max (measurable_const.min hg.continuous.measurable))
  have hb' (x) : φ x ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have ha : EqOn ψ φ (surface (periodic hT)) := by
    intro x hx
    simp only [φ,← he hx,min_eq_right (hb x hx).2,max_eq_right (hb x hx).1]
  have hl' (x) (hx : x ∈ surface (periodic hT)) (y) (hy : y ∈ surface (periodic hT)) :
      |φ x - φ y| ≤ max 1 (L : ℝ) * dist x y := by
    rw [← ha hx,← ha hy,← Real.dist_eq]
    exact (lipschitzOnWith_iff_dist_le_mul.mp hl x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  have hi : (∫ x, ψ x ∂flat (periodic hT)) = ∫ x, φ x ∂flat (periodic hT) :=
    integral_congr_ae ((regular_full hT).mono fun _ hx => ha (regular_subset _ hx))
  rw [hi] at hp ⊢
  obtain ⟨A,c,hA,hc,h⟩ := e.visits_meas (le_max_left _ _) hφ hb' hl' hp
  refine ⟨A,c,hA,hc,fun n => le_of_eq_of_le (measure_congr ?_) (h n)⟩
  filter_upwards [regular_full hT] with x hx
  obtain ⟨u,rfl⟩ := hx
  have heq (j : ℕ) : ψ ((nextPoint hT)^[j] (u.point (periodic hT) 0)) =
      φ ((sectionMap hT P)^[j] (u.point (periodic hT) 0)) := by
    rw [(e.iterates u j).1,(e.iterates u j).2]
    exact ha ⟨_,u.on_section (j : ℤ),rfl⟩
  simp only [heq]

end Flows.Billiards3D.Section
