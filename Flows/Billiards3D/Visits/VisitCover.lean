import Flows.Billiards3D.Visits.VisitCost
import Mathlib.Tactic.Choose

/-! # Summation over all exceptional observation indices, Lemma 20.6(i) -/

open MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Visits
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {A n k : ℕ} {K r η : ℝ}
  {R : ℤ → X → X} {g : ℕ → X → ℝ}

/-- More than the allowed number of observation
indices have a cutoff attaining one in a nearby window. -/
def excess (R : ℤ → X → X) (g : ℕ → X → ℝ) (n k : ℕ) (η : ℝ) :=
  {x | ∃ J ⊆ Finset.range n, η*n < (J.card:ℝ) ∧
    ∀ j ∈ J, ∃ p : Mark, k < p.2 ∧ (j:ℤ) ∈ window 5 p ∧ g p.2 (R p.1 x) = 1}

omit [MeasurableSpace X] in
/-- A finite witness suffices even if the scales available
at one center are unbounded. -/
theorem witness {x : X} (hx : x ∈ excess R g n k η) (A : ℕ) :
    ∃ N : ℕ, ∃ s ⊆ grid n k N, (s : Set Mark).Pairwise (Apart A) ∧
      η/(2*((A:ℝ)+5)+1)*n ≤ (∑ p ∈ s, (p.2:ℝ)) ∧ x ∈ hits R g s := by
  classical
  obtain ⟨J,hJ,hc,hh⟩ := hx
  choose! p hk hw hg using hh
  let t := J.image p
  obtain ⟨s,hs,hp,hu⟩ := pack A t
  refine ⟨t.sup Prod.snd,s,?_,hp,?_,?_⟩
  · intro q hq
    have hm := Finset.le_sup (f := Prod.snd) (hs hq)
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (hs hq)
    have hj' := Finset.mem_range.mp (hJ hj)
    have hjw := Finset.mem_Icc.mp (hw j hj)
    exact mem_grid.mpr ⟨⟨hk _ hj,hm⟩,by omega⟩
  · have hpos (q) (hq : q ∈ s) : 0 < q.2 := by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (hs hq)
      exact Nat.zero_lt_of_lt (hk j hj)
    have hsub : J.image (fun j : ℕ => (j:ℤ)) ⊆ s.biUnion (window (A+5)) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact hu (Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem p hj,hw j hj⟩)
    have hle := (Finset.card_le_card hsub).trans (length_charge (A+5) s hpos)
    rw [Finset.card_image_of_injective _ Nat.cast_injective] at hle
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (2*((A:ℝ)+5)+1)]
    exact hc.le.trans (by exact_mod_cast hle)
  intro q hq
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (hs hq)
  exact hg _ hj

/-- A uniform exponential estimate for all observation lengths
follows from the separated intersection estimate. -/
theorem count (hK : 0 ≤ K) (hr : 0 < r) (hη : 0 < η) (k₀ : ℕ)
    (he : ∀ s : Finset Mark, (∀ p ∈ s, k₀ < p.2) → (s : Set Mark).Pairwise (Apart A) →
      μ (hits R g s) ≤ ENNReal.ofReal (∏ p ∈ s, K * exp (-(2*r)*p.2))) :
    ∃ k ≥ k₀, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      μ (excess R g n k η) ≤ ENNReal.ofReal (exp (-c*n)) := by
  let b := η/(2*((A:ℝ)+5)+1)
  let c := r*b/2
  have hc : 0 < c := by unfold c b; positivity
  obtain ⟨k,hk,hcost⟩ := grid_cost hr hK hc k₀
  refine ⟨k,hk,c,hc,?_⟩
  intro n hn
  let E := fun N : ℕ => {x | ∃ s ⊆ grid n k N, (s : Set Mark).Pairwise (Apart A) ∧
    b*n ≤ (∑ p ∈ s, (p.2:ℝ)) ∧ x ∈ hits R g s}
  have hm : Monotone E := by
    intro m M h x hx
    obtain ⟨s,hs,h'⟩ := hx
    refine ⟨s,fun p hp => ?_,h'⟩
    obtain ⟨⟨hl,hu⟩,hi⟩ := mem_grid.mp (hs hp)
    exact mem_grid.mpr ⟨⟨hl,hu.trans h⟩,hi⟩
  have hsub : excess R g n k η ⊆ ⋃ N, E N :=
    fun _ hx => Set.mem_iUnion.mpr (witness hx A)
  refine (measure_mono hsub).trans (le_of_tendsto (tendsto_measure_iUnion_atTop hm) ?_)
  refine Filter.Eventually.of_forall fun N => ?_
  have he' (s : Finset Mark) (hs : s ⊆ grid n k N) :=
    he s (fun _ hp => lt_of_le_of_lt hk (mem_grid.mp (hs hp)).1.1)
  refine (sum_selections (b := b*n) _ (hits R g) hK hr he').trans
    (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
  have h := hcost n hn N
  unfold c at *
  linarith

end Flows.Billiards3D.Visits
