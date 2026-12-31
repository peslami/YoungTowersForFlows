module

public import Flows.Anosov.RelativeMotion.RelativeShortArcs

/-! # Uniform relative derivatives on short intervals -/

@[expose] public section
open Set Filter Real Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- For Lemma 13.1. Limit of the relative derivative.
Include the finite passage error and both continuity assertions. -/
structure Limit (s : Finset (Box A)) (U : Box A) (I J : Set ℝ) (y r D B q : ℝ)
    (l : ℝ → ℝ → ℝ) : Prop where
  uniform : UniformOn I J l
  continuous : ∀ x ∈ I, ContinuousOn (l x) J
  unit : ∀ x ∈ I, l x y = 1
  range : ∀ x ∈ I, ∀ z ∈ J, l x z ∈ Icc (exp (-D)) (exp D)
  finite : ∀ x ∈ I, ∀ n (R : Slice U n r) (S : Itinerary A n), R.Tracks s S →
    x ∈ R.I → J ⊆ R.J → ∀ i ≤ n, ∀ z ∈ J,
      rho S.g i y z ∈ Icc (exp (-D)) (exp D) ∧ dist (rho S.g i y z) (l x z) ≤ B*q^i

/-- Limit in a specified atlas.
Use the given bounds on one-step coordinate changes. -/
theorem uniform_for (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ U ∈ s, p ∈ U.core) {m H η : ℝ}
    (hm : 0 < m) (hH : 0 ≤ H) (he : 0 < η)
    (hb : ∀ U ∈ s, ∀ V ∈ s, ∀ a, Estimate η m H U V a) :
    ∃ r δ D B q : ℝ,
      0 < r ∧ 0 < δ ∧ 0 ≤ D ∧ 0 ≤ B ∧ 0 < q ∧ q < 1 ∧
      ∀ U ∈ s, ∀ I ⊆ ball (0:ℝ) U.r, ∀ J ⊆ ball (0:ℝ) U.r,
      OrdConnected J → ∀ y ∈ J, J ⊆ ball y δ →
      (∃ l, Limit s U I J y r D B q l) ∧
      ∀ x ∈ I, ∀ n : ℕ, ∃ (R : Slice U n r) (S : Itinerary A n),
        R.Tracks s S ∧ x ∈ R.I ∧ J ⊆ R.J := by
  obtain ⟨r,D,B,q,hr,hB,hq,hq',hd⟩ := disks s hn hc hm hH he hb
  choose δ hδ ha using fun U : Box A => short_arcs U hr
  obtain ⟨W,hW,hw⟩ := Finset.exists_min_image s δ hn
  refine ⟨r,δ W,|D|,B,q,hr,hδ _,abs_nonneg _,hB,hq,hq',?_⟩
  intro U hu I hI J hJ ho y hy hj
  obtain ⟨l,hl,hl'⟩ := hd U hu I J ho
    ⟨y,hy,fun x hx => ha U x (hI hx) J hJ y hy
      (hj.trans (ball_subset_ball (hw U hu)))⟩ y hy
  have hg : Icc (exp (-D)) (exp D) ⊆ Icc (exp (-|D|)) (exp |D|) :=
    Icc_subset_Icc (exp_le_exp.mpr (neg_le_neg (le_abs_self _))) (exp_le_exp.mpr (le_abs_self _))
  refine ⟨⟨l,hl,fun x hx => (hl' x hx).1,?_,
    fun x hx z hz => hg ((hl' x hx).2.1 z hz),?_⟩,fun x hx => (hl' x hx).2.2.1⟩
  · intro x hx
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul B
    rw [mul_zero] at ht
    have ht' : dist (1:ℝ) (l x y) ≤ 0 := by
      apply ge_of_tendsto ht
      filter_upwards with n
      obtain ⟨R,S,hS,hx',hJ'⟩ := (hl' x hx).2.2.1 n
      obtain ⟨hb,hb'⟩ := (hl' x hx).2.2.2 n R S hS hx' hJ' n le_rfl y hy
      have hn : deriv (coord S.g n) y ≠ 0 := by
        intro hn
        have hp := (exp_pos _).trans_le hb.1
        simp [rho,hn] at hp
      simpa only [rho,div_self hn] using hb'
    exact (dist_le_zero.mp ht').symm
  intro x hx n R S hS hx' hJ' i hi z hz
  obtain ⟨hb,hb'⟩ := (hl' x hx).2.2.2 n R S hS hx' hJ' i hi z hz
  exact ⟨hg hb,hb'⟩

/-- Short intervals for the flow.
Choose an atlas and constants independent of the labels. -/
theorem uniform (A : Flow M) :
    ∃ (s : Finset (Box A)) (r δ D B q : ℝ), s.Nonempty ∧
      (∀ p : M, ∃ U ∈ s, p ∈ U.core) ∧
      0 < r ∧ 0 < δ ∧ 0 ≤ D ∧ 0 ≤ B ∧ 0 < q ∧ q < 1 ∧
      ∀ U ∈ s, ∀ I ⊆ ball (0:ℝ) U.r, ∀ J ⊆ ball (0:ℝ) U.r,
      OrdConnected J → ∀ y ∈ J, J ⊆ ball y δ →
      (∃ l, Limit s U I J y r D B q l) ∧
      ∀ x ∈ I, ∀ n : ℕ, ∃ (R : Slice U n r) (S : Itinerary A n),
        R.Tracks s S ∧ x ∈ R.I ∧ J ⊆ R.J := by
  obtain ⟨η,he,he',_,_,s,hn,hc,hD⟩ := disk_atlas A
  obtain ⟨m,H,hm,hH,h⟩ := constants_flight he he'.le s hn
    (fun U hU p hp => (hD U hU p hp).regular)
  obtain ⟨r,δ,D,B,q,hr⟩ := uniform_for s hn hc hm hH he h
  exact ⟨s,r,δ,D,B,q,hn,hc,hr⟩

end Flows.Anosov.Relative
