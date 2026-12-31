import Flows.Billiards3D.Visits.VisitGrid
import Flows.Billiards3D.Visits.VisitSeparated

/-! # Sum the separated intersection estimates of Lemma 20.6(i) -/

open MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Visits
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {A : ℕ} {K r b : ℝ}

/-- Keep half the exponential decay to pay for the length
of a separated selection. -/
theorem charge (s : Finset Mark) (hK : 0 ≤ K) (hr : 0 < r)
    (h : b ≤ ∑ p ∈ s, (p.2:ℝ)) :
    (∏ p ∈ s, K * exp (-(2*r)*p.2)) ≤
      exp (-r*b) * ∏ p ∈ s, K * exp (-r*p.2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hr.le)))
    (Finset.prod_nonneg fun _ _ => mul_nonneg hK (exp_pos _).le))
  rw [Finset.mul_sum,exp_sum,← Finset.prod_mul_distrib]
  exact le_of_eq (Finset.prod_congr rfl fun p _ => by
    rw [← mul_assoc,mul_comm _ K,mul_assoc,← exp_add]
    congr 2
    ring)

/-- Sum over subsets of the finite grid of possible marks. -/
theorem sum_selections (d : Finset Mark) (E : Finset Mark → Set X)
    (hK : 0 ≤ K) (hr : 0 < r)
    (he : ∀ s ⊆ d, (s : Set Mark).Pairwise (Apart A) →
      μ (E s) ≤ ENNReal.ofReal (∏ p ∈ s, K * exp (-(2*r)*p.2))) :
    μ {x | ∃ s ⊆ d, (s : Set Mark).Pairwise (Apart A) ∧
        b ≤ (∑ p ∈ s, (p.2:ℝ)) ∧ x ∈ E s} ≤
      ENNReal.ofReal (exp (-r*b + ∑ p ∈ d, K * exp (-r*p.2))) := by
  classical
  let t := d.powerset.filter fun (s : Finset Mark) =>
    (s : Set Mark).Pairwise (Apart A) ∧ b ≤ ∑ p ∈ s, (p.2:ℝ)
  let f := fun p : Mark => K * exp (-r*p.2)
  have hf (p) : 0 ≤ f p := mul_nonneg hK (exp_pos _).le
  have hg (s : Finset Mark) : 0 ≤ exp (-r*b) * ∏ p ∈ s, f p :=
    mul_nonneg (exp_pos _).le (Finset.prod_nonneg fun p _ => hf p)
  refine le_trans (measure_mono (t := ⋃ s ∈ t, E s) ?_) ((measure_biUnion_finset_le _ _).trans ?_)
  · rintro x ⟨s,hs,hp,hl,hx⟩
    exact Set.mem_iUnion₂.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hp,hl⟩,hx⟩
  rw [exp_add]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (prod_one_add_le_exp_sum d hf) (exp_pos _).le))
  rw [Finset.prod_one_add,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun s _ => hg s)]
  refine (Finset.sum_le_sum ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  intro s hs
  obtain ⟨hd,hp,hl⟩ := Finset.mem_filter.mp hs
  exact (he s (Finset.mem_powerset.mp hd) hp).trans (ENNReal.ofReal_le_ofReal (charge s hK hr hl))

end Flows.Billiards3D.Visits
