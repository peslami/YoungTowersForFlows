module

public import Flows.Framework.Profiles.FiniteObservations
public import Flows.Framework.Profiles.TentPairing

/-! # Convergence of observations in increasing scale order -/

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

/-- Convergence of the observations of the averages.
At fixed future apply the L² pairing estimate. A common height
bound on the enlarged interval gives domination in the future. -/
theorem average_observation_limit (u : Profile X Y) (ψ : BorelFlow M) (ho : Measurable o)
    (hn : ν univ = 1) (t : ℝ) (hg : Measurable g) (hb : ∀ p, |g p| ≤ L)
    (hq : 0 ≤ Q) :
    Tendsto (fun n => (u.average (dyadicWidth Q n) (width_bounds hq n).1).observe ψ o ν t g)
      atTop (𝓝 (u.observe ψ o ν t g)) := by
  let _ : IsFiniteMeasure ν := ⟨by rw [hn]; exact ENNReal.one_lt_top⟩
  obtain ⟨R,K,hr,hk,hs,hu⟩ := u.bounded
  let w (n : ℕ) := u.average (dyadicWidth Q n) (width_bounds hq n).1
  let F (n : ℕ) (x : X) := ∫ s, (w n).contribution ψ o t g x s
  refine tendsto_integral_of_dominated_convergence (F := F)
    (f := fun x => ∫ s, u.contribution ψ o t g x s)
    (fun _ => (1+2*(R+1))*K*|L|)
    (fun n => ((w n).integrable_contribution ψ ho hn t hg hb).2.aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_)
  · have ht (z s) (h : R+1 ≤ |s|) : (w n).value z s = 0 := by
      have hw := (width_bounds hq n).2.1.trans (width_bounds hq n).2.2
      exact average_support (hs z) (dyadicWidth Q n) s (by linarith)
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Real.norm_eq_abs]
    exact (height_integral ψ ho t hg hb hk (by linarith : 1 ≤ R+1) ht
      (fun z => (hu z).average (u.slice z) (width_bounds hq n).1) x).2
  · have hm : Measurable (fun s => g (ψ.act (t+s) (o (x,u.past)))) :=
      hg.comp (ψ.measurable.comp ((measurable_const.add measurable_id).prodMk measurable_const))
    have hf := (memLp_two_iff_integrable_sq (u.slice x).aestronglyMeasurable).mpr (hu x).2.1
    exact average_pairing_limit hf (hs x) hm (fun _ => hb _) hq

/-- Lemma 5.2 (Observation series). Sum the observations of
the outputs applied to their corresponding inputs in index order.
The time is arbitrary and the test need only be bounded and Borel. -/
theorem observation_series (u : Profile X Y) (ψ : BorelFlow M) (ho : Measurable o)
    (hn : ν univ = 1) (t : ℝ) (hg : Measurable g) (hb : ∀ p, |g p| ≤ L)
    (hq : 0 ≤ Q) :
    Tendsto (fun n => ∑ i ∈ Finset.range n,
      ((u.scaleInput Q i).output Q i).observe ψ o ν t g)
      atTop (𝓝 (u.observe ψ o ν t g)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp_rw [u.finite_observations ψ ho hn t hg hb Q]
  exact u.average_observation_limit ψ ho hn t hg hb hq

end Profile
end
end Flows.Framework
