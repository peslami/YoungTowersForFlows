module

public import Flows.Framework.Profiles.AmplitudePartition
public import Flows.Framework.Profiles.AmplitudeBounds

/-! # Additivity of window observations on one plaque -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology
namespace Profile
variable [MeasurableSpace Y] [MeasurableSpace M] {ψ : BorelFlow M} {o : X × Y → M}
    {ν : Measure X} {g : M → ℝ}
variable {n : ℕ} {p : ℕ → Profile X Y}

omit [MeasurableSpace Y] in
/-- Window of a finite sum. Each tent product
is integrable before taking the translated difference. -/
theorem sum_output (he : ∀ x s, ∑ k ∈ Finset.range n, (p k).value x s = u.value x s)
    (Q : ℝ) (i : ℕ) (x : X) (s : ℝ) :
    ∑ k ∈ Finset.range n, ((p k).output Q i).value x s = (u.output Q i).value x s := by
  have ha (r z : ℝ) :
      ∑ k ∈ Finset.range n, tentAverage r ((p k).value x) z = tentAverage r (u.value x) z := by
    have hi (k : ℕ) : LocallyIntegrable ((p k).value x) volume := by
      obtain ⟨R,K,hr,hk,hs,hu⟩ := (p k).bounded
      exact ((hu x).integral ((p k).slice x) hk hr (hs x)).1.locallyIntegrable
    unfold tentAverage
    rw [← integral_finsetSum _ (fun k _ => tent_product (hi k) r z)]
    simp only [← Finset.mul_sum,he]
  by_cases h : i = 0
  · simp [output_eq,heightOutput,h,ha]
  simp [output_eq,heightOutput,h,Finset.sum_sub_distrib,ha]

/-- Observation of the pieces. The common past
fixes the point of evaluation of the test at each future and height. -/
theorem sum_observe_output (hp : ∀ k < n, (p k).past = u.past)
    (he : ∀ x s, ∑ k ∈ Finset.range n, (p k).value x s = u.value x s)
    (ψ : BorelFlow M) (ho : Measurable o) (hn : ν univ = 1)
    (Q : ℝ) (i : ℕ) (t : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ L) :
    ∑ k ∈ Finset.range n, ((p k).output Q i).observe ψ o ν t g =
      (u.output Q i).observe ψ o ν t g := by
  let w (k : ℕ) := (p k).output Q i
  have hi (k) := (w k).integrable_contribution ψ ho hn t hg hb
  change (∑ k ∈ Finset.range n, ∫ x, ∫ s, (w k).contribution ψ o t g x s ∂volume ∂ν) = _
  rw [← integral_finsetSum _ (fun k _ => (hi k).2)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← integral_finsetSum _ (fun k _ => (hi k).1 x)]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  change ∑ k ∈ Finset.range n, (w k).contribution ψ o t g x s =
    (u.output Q i).contribution ψ o t g x s
  simp only [w,contribution,output_past]
  rw [← sum_output he Q i x s,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k hk => by rw [hp k (Finset.mem_range.mp hk)]

/-- Mass of the pieces. Take the constant test
at index zero where the window preserves mass. -/
theorem sum_mass (hp : ∀ k < n, (p k).past = u.past)
    (he : ∀ x s, ∑ k ∈ Finset.range n, (p k).value x s = u.value x s)
    (ψ : BorelFlow M) (ho : Measurable o) (hn : ν univ = 1) :
    ∑ k ∈ Finset.range n, (p k).mass ν = u.mass ν := by
  have h := sum_observe_output hp he ψ ho hn 1 0 0
    (g := fun _ => 1) measurable_const (L := 1) (fun _ => by simp)
  have e (v : Profile X Y) : v.observe ψ o ν 0 (fun _ => 1) = v.mass ν := by
    simp [observe,mass]
  simpa only [e,output_mass,ite_true] using h

end Profile
end
end Flows.Framework
