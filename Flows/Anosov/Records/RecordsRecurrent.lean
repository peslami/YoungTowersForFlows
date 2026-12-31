module

public import Flows.Anosov.Records.RecordsAssigned

/-! # Records crossing a prescribed scale -/

@[expose] public section
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Records.ArcPartitions
variable {I : ArcCell} {l : ℝ} {f : ℕ → ℝ → ℝ}
    (P : ArcPartitions I f l) {h : ℕ → ℝ → ℝ} {x : ℝ} {ν : Measure ℝ}

/-- Initial record.
Use the sole block at time zero. -/
theorem first_record (hx : x ∈ I.labels) : Record h 0 (P.cell 0 x) := by
  refine ⟨x,((P.atBlock 0).contains hx).2,?_⟩
  intro i hi
  exact le_of_eq (by rw [Nat.eq_zero_of_le_zero hi])

/-- Repeated records.
Intersect the full measure statements for countably many cells and times. -/
theorem recurrent (hh : ∀ n, ∀ Q ∈ (P.atBlock n).cells, Record h n Q.labels →
    ∀ᵐ x ∂ν, x ∈ Q.labels → ∃ k, Hit h P.cell n x k) :
    ∀ᵐ x ∂ν, x ∈ I.labels → ∀ j : ℕ, ∃ n ≥ j, Record h n (P.cell n x) := by
  have ht : ∀ᵐ x ∂ν, ∀ n, ∀ Q ∈ (P.atBlock n).cells, Record h n Q.labels →
      x ∈ Q.labels → ∃ k, Hit h P.cell n x k := by
    apply ae_all_iff.mpr
    intro n
    apply (ae_ball_iff (P.atBlock n).finite.countable).mpr
    intro Q hQ
    by_cases hr : Record h n Q.labels
    · exact (hh n Q hQ hr).mono fun _ hx _ => hx
    · exact ae_of_all _ fun _ hr' => (hr hr').elim
  filter_upwards [ht] with x hx hI j
  induction j with
  | zero => exact ⟨0,le_rfl,P.first_record hI⟩
  | succ j ih =>
    obtain ⟨n,hn,hr⟩ := ih
    obtain ⟨h₁,h₂⟩ := (P.atBlock n).contains hI
    obtain ⟨k,hk,hr'⟩ := hx n _ h₁ hr h₂
    exact ⟨n+k,by omega,hr'⟩

/-- Record below the threshold.
Allow equality in the scale comparison. -/
def Below (h : ℕ → ℝ → ℝ) (s : ℕ → ArcCell → ℝ) (d : ℝ) (n : ℕ) (x : ℝ) :=
  Record h n (P.cell n x) ∧ s n ((P.atBlock n).containing x) ≤ d

variable {s : ℕ → ArcCell → ℝ} {d : ℝ}

/-- Measurable crossing condition.
Combine record and assigned scale. -/
theorem below_measurable (n : ℕ) : MeasurableSet {x | P.Below h s d n x} :=
  (P.atBlock n).measurable_cases (fun Q => Record h n Q.labels ∧ s n Q ≤ d)

/-- First crossing.
Use exponential shrinkage along the recurrent records. -/
theorem crossing {A c W : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hr : ∀ j : ℕ, ∃ n ≥ j, Record h n (P.cell n x))
    (hs : ∀ n, Record h n (P.cell n x) →
      s n ((P.atBlock n).containing x) ≤ A * exp (-(c*n)) * W) :
    ∃ n, P.Below h s d n x ∧ ∀ j < n, ¬ P.Below h s d j x := by
  classical
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hu : Tendsto (fun n : ℕ => A * exp (-(c*n)) * W) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,zero_mul] using (ht.const_mul A).mul_const W
  obtain ⟨j,hj⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds hd))
  obtain ⟨n,hn,hn'⟩ := hr j
  have he : ∃ k, P.Below h s d k x := ⟨n,hn',(hs n hn').trans (hj n hn).le⟩
  exact ⟨_,Nat.find_spec he,fun _ hi => Nat.find_min he hi⟩

end Flows.Anosov.Records.ArcPartitions
