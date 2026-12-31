module

public import Flows.Anosov.RelativeMotion.RelativeSubdivide

/-! # Relative derivative on the full interval of stable labels -/

@[expose] public section
open Set Filter Real Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {s : Finset (Box A)} {U : Box A} {I J : Set ℝ}
    {r D B q y x : ℝ} {l : ℝ → ℝ → ℝ}

/-- Uniform convergence over tracked passages.
Allow the itinerary to vary with the depth. -/
theorem Limit.converges (h : Limit s U I J y r D B q l) (hq : 0 < q) (hq' : q < 1)
    (hx : x ∈ I) {n : ℕ → ℕ} (hn : ∀ i, i ≤ n i)
    (R : ∀ i, Slice U (n i) r) (S : ∀ i, Itinerary A (n i))
    (hs : ∀ i, (R i).Tracks s (S i)) (hI : ∀ i, x ∈ (R i).I)
    (hJ : ∀ i, J ⊆ (R i).J) :
    TendstoUniformlyOn (fun i => rho (S i).g i y) (l x) atTop J := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul B
  rw [mul_zero] at ht
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually_lt_const hε] with i hi
  intro z hz
  rw [dist_comm]
  exact (h.finite x hx _ (R i) (S i) (hs i) (hI i) (hJ i) i (hn i) z hz).2.trans_lt hi

/-- Full intervals in a specified atlas.
Retain the chosen boxes while extending the width. -/
theorem relative_derivatives_for (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ U ∈ s, p ∈ U.core) {m H η : ℝ}
    (hm : 0 < m) (hH : 0 ≤ H) (he : 0 < η)
    (hb : ∀ U ∈ s, ∀ V ∈ s, ∀ a, Estimate η m H U V a) :
    ∃ r δ D B q : ℝ,
      0 < r ∧ 0 < δ ∧ 0 ≤ D ∧ 0 ≤ B ∧ 0 < q ∧ q < 1 ∧
      ∀ U ∈ s, ∀ I ⊆ ball (0:ℝ) U.r, ∀ J ⊆ ball (0:ℝ) U.r,
      OrdConnected J → ∀ y ∈ J,
      (∃ l, Limit s U I J y r D B q l) ∧
      (J ⊆ ball y δ → ∀ x ∈ I, ∀ n : ℕ, ∃ (R : Slice U n r) (S : Itinerary A n),
        R.Tracks s S ∧ x ∈ R.I ∧ J ⊆ R.J) := by
  obtain ⟨r,δ,D,B,q,hr,hδ,hD,hB,hq,hq',h⟩ := uniform_for s hn hc hm hH he hb
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt (2/δ) (show (1:ℝ) < 2 by norm_num)
  obtain ⟨d,k,hd,hk,hs⟩ := subdivide hD hB
    (s := s) (δ := δ) (r := r) (q := q)
    (fun U hu I hI J hJ ho y hy hj => (h U hu I hI J hJ ho y hy hj).1) n
  refine ⟨r,δ,d,k,q,hr,hδ,hd,hk,hq,hq',?_⟩
  intro U hu I hI J hJ ho y hy
  refine ⟨hs U hu I hI J hJ ho (-1) 1 ?_ ?_ y hy,
    fun hj => (h U hu I hI J hJ ho y hy hj).2⟩
  · intro z hz
    have h₁ := mem_ball.mp (hJ hz)
    rw [Real.dist_eq,sub_zero,abs_lt] at h₁
    exact ⟨by linarith [U.size,h₁.1],by linarith [U.size,h₁.2]⟩
  rw [show (1:ℝ)-(-1) = 2 by norm_num]; exact (div_lt_iff₀ hδ).mp hn'

/-- Uniform relative derivatives.
Choose one atlas with bounds uniform over all disks and normalizations. -/
theorem relative_derivatives (A : Flow M) :
    ∃ (s : Finset (Box A)) (r δ D B q : ℝ), s.Nonempty ∧
      (∀ p : M, ∃ U ∈ s, p ∈ U.core) ∧
      0 < r ∧ 0 < δ ∧ 0 ≤ D ∧ 0 ≤ B ∧ 0 < q ∧ q < 1 ∧
      ∀ U ∈ s, ∀ I ⊆ ball (0:ℝ) U.r, ∀ J ⊆ ball (0:ℝ) U.r,
      OrdConnected J → ∀ y ∈ J,
      (∃ l, Limit s U I J y r D B q l) ∧
      (J ⊆ ball y δ → ∀ x ∈ I, ∀ n : ℕ, ∃ (R : Slice U n r) (S : Itinerary A n),
        R.Tracks s S ∧ x ∈ R.I ∧ J ⊆ R.J) := by
  obtain ⟨η,he,he',_,_,s,hn,hc,hD⟩ := disk_atlas A
  obtain ⟨m,H,hm,hH,h⟩ := constants_flight he he'.le s hn
    (fun U hU p hp => (hD U hU p hp).regular)
  obtain ⟨r,δ,D,B,q,hr⟩ := relative_derivatives_for s hn hc hm hH he h
  exact ⟨s,r,δ,D,B,q,hn,hc,hr⟩

end Flows.Anosov.Relative
