import Flows.Billiards3D.LocalErgodicity.CompactApproximation
import Flows.Billiards3D.LocalErgodicity.HalfOrbitTail
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Sparse common sampling for all exponential rates -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u v : Orbit T} {e t α k b B r C : ℝ}
local notation "X" => E3 × E3
variable {x y z : X} {Y Z Q : Set (X)}

namespace Hopf
local notation "m" => T.muFlat (offset T)
variable {A : Set (X)}

theorem approx_set {μ : Measure (X)} [IsFiniteMeasure μ] (hm : MeasurableSet A)
    (hp : IsPeriodic A) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ W : Set (X), MeasurableSet W ∧ IsPeriodic W ∧ μ Wᶜ ≤ ε ∧
      ∃ δ > (0:ℝ), ∀ x ∈ W, ∀ y ∈ W, dist x y < δ → (x ∈ A ↔ y ∈ A) := by
  obtain ⟨K,hK,hk,h₁⟩ := inner (μ:=μ) hm hp (ENNReal.half_pos he).ne'
  obtain ⟨L,hL,hl,h₂⟩ := inner (μ:=μ) hm.compl (fun a x => not_congr (hp a x))
    (ENNReal.half_pos he).ne'
  obtain ⟨δ,hδ,hd⟩ := separated hK hL (disjoint_compl_right.mono hk hl)
  refine ⟨copies K ∪ copies L,(copies_meas hK.measurableSet).union (copies_meas hL.measurableSet),
    fun a x => or_congr (copies_periodic _ a x) (copies_periodic _ a x),?_,δ,hδ,?_⟩
  · have hs : (copies K ∪ copies L)ᶜ ⊆ (A \ copies K) ∪ (Aᶜ \ copies L) := by tauto_set
    exact (measure_mono hs).trans ((measure_union_le _ _).trans
      ((add_le_add h₁.le h₂.le).trans_eq (ENNReal.add_halves _)))
  rintro x (hx|hx) y (hy|hy) hxy
  · exact iff_of_true (hk hx) (hk hy)
  · exact (not_lt_of_ge (hd _ hx _ hy) hxy).elim
  · exact (not_lt_of_ge (hd _ hy _ hx) (by rwa [dist_comm])).elim
  exact iff_of_false (hl hx) (hl hy)

theorem sample_times (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) :
    ∃ J : ℕ → ℕ, ∀ D r : ℝ, 0 < D → 0 < r →
      ∀ᶠ n in atTop, D * exp (-r * J n) < δ n := by
  have aux (n : ℕ) : ∃ j : ℕ, ((n:ℝ)+1) * exp (-((n:ℝ)+1)⁻¹ * j) < δ n := by
    have ht : Tendsto (fun j : ℕ => ((n:ℝ)+1) * exp (-((n:ℝ)+1)⁻¹ * j)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
          (show -((n:ℝ)+1)⁻¹ < 0 by simp;positivity))).const_mul ((n:ℝ)+1)
    exact (ht.eventually (gt_mem_nhds (hδ n))).exists
  choose J hJ using aux
  refine ⟨J,?_⟩
  intro D r _ hr
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop D),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r⁻¹)] with n hn hd
  have hu : ((n:ℝ)+1)⁻¹ ≤ r := (inv_le_comm₀ (by positivity) hr).mpr (by linarith)
  exact lt_of_le_of_lt (mul_le_mul (show D ≤ (n:ℝ)+1 by linarith)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu) (Nat.cast_nonneg _)))
    (exp_pos _).le (by positivity)) (hJ n)

def sampleSet (T : Table) (J : ℕ → ℕ) (W : ℕ → Set (X)) : Set (X) :=
  regularSection T ∩ {p | ∀ back : Bool, ∀ᶠ n in atTop, sectionIterate T (signedIndex back (J n)) p ∈ W n}

theorem sample_meas (hT : T.FiniteHorizon) (J : ℕ → ℕ) {W : ℕ → Set (X)}
    (hm : ∀ n, MeasurableSet (W n)) : MeasurableSet (sampleSet T J W) := by
  apply (regularSection_meas hT).inter
  simp only [eventually_atTop,ofPred_forall,ofPred_exists]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => (hm n).preimage (sectionIterate_meas T _)

theorem sample_periodic (hT : T.FiniteHorizon) (J : ℕ → ℕ) {W : ℕ → Set (X)}
    (hp : ∀ n, IsPeriodic (W n)) : IsPeriodic (sampleSet T J W) := by
  intro a p
  rw [sampleSet,mem_inter_iff,mem_inter_iff,regularSection_periodic hT]
  refine and_congr_right ?_
  rintro ⟨w,rfl⟩
  simp only [mem_ofPred_eq,sectionIterate_lift hT,sectionIterate_eq hT,zero_add,hp _ a]

theorem sample_ae (hT : T.FiniteHorizon) (J : ℕ → ℕ) {W : ℕ → Set (X)}
    (hm : ∀ n, MeasurableSet (W n)) (hp : ∀ n, IsPeriodic (W n))
    (hs : (∑' n, (m) (W n)ᶜ) ≠ ∞) :
    ∀ᵐ x ∂m, x ∈ sampleSet T J W := by
  have aux (back : Bool) : ∀ᵐ x ∂m, ∀ᶠ n in atTop, sectionIterate T (signedIndex back (J n)) x ∈ W n := by
    have hf : (∑' n, (m) (sectionIterate T (signedIndex back (J n)) ⁻¹' (W n)ᶜ)) ≠ ∞ := by
      simp only [fun n => sectionIterate_mass hT (hm n).compl (fun a x => not_congr (hp n a x))]
      exact hs
    simpa only [mem_preimage,mem_compl_iff,not_not] using ae_eventually_notMem hf
  exact (regularSection_ae hT).and (ae_all_iff.mpr aux)

end Hopf
end Flows.Billiards3D.Section.Polygon
end
