import Flows.Billiards3D.Visits.VisitPacking
import Flows.Billiards3D.Visits.VisitResidue

/-! # Separated intersections in Lemma 20.6(i) -/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Visits

variable {X : Type} [MeasurableSpace X] {U : Set (Measure X)}
variable {F : X → X} {a : ℕ → ℝ} {g : ℕ → X → ℝ}
variable {A : ℕ} {s : Finset Mark}

/-- Integrate from the earliest center. After each
normalization and transport the measure belongs to the same class. -/
theorem chain (hF : Measurable F)
    (h : ∀ p ∈ s, ∀ m : ℕ, A*p.2 ≤ m → Step U F (g p.2) m (a p.2))
    (hs : (s : Set Mark).Pairwise (Apart A)) {i : ℤ} (hi : ∀ p ∈ s, i ≤ p.1)
    (hi' : ∃ p ∈ s, i = p.1) :
    ∃ f : X → ℝ, Bound U f (∏ p ∈ s, a p.2) ∧
      ∀ x, (∀ p ∈ s, g p.2 (F^[(p.1-i).toNat] x) = 1) → f x = 1 := by
  classical
  induction s using Finset.strongInductionOn generalizing i with
  | _ s ih =>
    obtain ⟨p,hp,rfl⟩ := hi'
    let r := s.erase p
    have hr : r ⊆ s := Finset.erase_subset _ _
    rw [← Finset.mul_prod_erase s (fun x => a x.2) hp]
    by_cases he : r.Nonempty
    · obtain ⟨q,hq,hmin⟩ := r.exists_min_image Prod.fst he
      obtain ⟨f,hf,hone⟩ := ih r (Finset.erase_ssubset hp) (fun j hj => h j (hr hj))
        (hs.mono (Finset.coe_subset.mpr hr)) hmin ⟨q,hq,rfl⟩
      have hq' := hi q (hr hq)
      have hm : A*p.2 ≤ (q.1-p.1).toNat := by
        have hd := hs hp (hr hq) (Finset.mem_erase.mp hq).1.symm
        unfold Apart at hd
        omega
      refine ⟨_,(h p hp _ hm).prepend hF hf,?_⟩
      intro x hx
      have hx' : g p.2 x = 1 := by simpa using hx p hp
      rw [hx',one_mul]
      apply hone
      intro j hj
      have hj' := hmin j hj
      rw [← Function.iterate_add_apply,show (j.1-q.1).toNat + (q.1-p.1).toNat =
        (j.1-p.1).toNat by omega]
      exact hx j (hr hj)
    · have h0 : s.erase p = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      rw [h0,Finset.prod_empty,mul_one]
      exact ⟨_,(h p hp _ le_rfl).toBound,fun x hx => by simpa using hx p hp⟩

variable {μ : Measure X} {R : ℤ → X → X}

/-- At each marked time the cutoff attains one. -/
def hits (R : ℤ → X → X) (g : ℕ → X → ℝ) (s : Finset Mark) :=
  {x | ∀ p ∈ s, g p.2 (R p.1 x) = 1}

/-- Estimate the set where the product attains its maximum. -/
theorem level [IsFiniteMeasure μ] {f : X → ℝ} {b : ℝ}
    (hf : Bound U f b) (ha : (∫ x, f x ∂μ) ≤ b) :
    μ {x | f x = 1} ≤ ENNReal.ofReal b := by
  let E := {x | f x = 1}
  have he : MeasurableSet E := measurableSet_eq_fun hf.meas measurable_const
  have hfi : Integrable f μ := Integrable.of_bound hf.meas.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hf.range x).1]
      exact (hf.range x).2)
  have h : (∫ x, E.indicator (fun _ => (1:ℝ)) x ∂μ) ≤ b := by
    refine (integral_mono ((integrable_const _).indicator he) hfi ?_).trans ha
    intro x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      exact le_of_eq (Eq.symm hx)
    rw [indicator_of_notMem hx]
    exact (hf.range x).1
  rw [integral_indicator he,setIntegral_const,smul_eq_mul,mul_one] at h
  change μ E ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ E)]
  exact ENNReal.ofReal_le_ofReal h

/-- The separated intersection estimate with integer times.
The initial integration uses the given decomposition of the section measure. -/
theorem separated [IsFiniteMeasure μ] (hu : μ univ = 1) (hF : Measurable F)
    (hi : ∀ i E, MeasurableSet E → μ (R i ⁻¹' E) = μ E)
    (hr : ∀ᵐ x ∂μ, ∀ i j : ℤ, i ≤ j → F^[(j-i).toNat] (R i x) = R j x)
    (ha : ∀ f b, Bound U f b → (∫ x, f x ∂μ) ≤ b)
    (h : ∀ p ∈ s, ∀ m : ℕ, A*p.2 ≤ m → Step U F (g p.2) m (a p.2))
    (hs : (s : Set Mark).Pairwise (Apart A)) :
    μ (hits R g s) ≤ ENNReal.ofReal (∏ p ∈ s, a p.2) := by
  by_cases he : s.Nonempty
  · obtain ⟨p,hp,hmin⟩ := s.exists_min_image Prod.fst he
    obtain ⟨f,hf,hf'⟩ := chain hF h hs hmin ⟨p,hp,rfl⟩
    have hm : MeasurableSet {x | f x = 1} := measurableSet_eq_fun hf.meas measurable_const
    refine le_trans ?_ (level hf (ha _ _ hf))
    rw [← hi p.1 _ hm]
    apply measure_mono_ae
    filter_upwards [hr] with x hx hhit
    apply hf'
    intro q hq
    rw [hx _ _ (hmin q hq)]
    exact hhit q hq
  rw [Finset.not_nonempty_iff_eq_empty.mp he]
  simp [hits,hu]

end Flows.Billiards3D.Visits
