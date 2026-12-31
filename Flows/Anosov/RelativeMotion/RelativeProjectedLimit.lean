module

public import Flows.Anosov.RelativeMotion.RelativeExpansion
public import Flows.Anosov.Visits.PassageReference

/-! # Relative derivative and finite bounds for the circuit time -/

@[expose] public section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flows.Anosov.Flow Flows.Anosov.Flow.Normal Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M}

/-- Relative derivative formula.
Choose one consistent itinerary at each initial label before varying the height. -/
theorem Parameters.projected_limit (P : Parameters A) (h : Reference A V) (H : ℝ) :
    ∃ σ > 0, ∃ l > 0, ∃ K > 0, ∀ U ∈ P.s, ∀ I ⊆ ball (0:ℝ) U.r,
    ∀ a b : ℝ, a < b → Icc a b ⊆ ball (0:ℝ) U.r →
    ∀ y ∈ Icc a b, Icc a b ⊆ ball y σ →
    ∃ W : ℝ → ℝ → ℝ, Limit P.s U I (Icc a b) y P.r P.D P.B P.q W ∧
    ∀ x ∈ I, ∃ T : Chain A, Stops P U T x (Icc a b) l ∧ ∀ τ : ℝ, |τ| ≤ H →
    let J := fun i : ℕ => h.jac i (A.act τ (disk U.b (x,y)))
    let L := T.linearPart U (W x) x y
    (∀ i : ℕ, ∀ z ∈ Icc a b, ‖T.adjusted (W x) y i x z‖ ≤ K * (P.q^i * J i)) ∧
    (Summable (fun i => P.q^i * J i) →
      TendstoUniformlyOn (fun m z => T.block (W x) y m (x,z)) (T.series (W x) x y)
        atTop (Icc a b) ∧
      PowerLimit (Icc a b) P.α
        (fun v z t => ((A.coefficients U.b).time x (x+v) z t -
          ell (W x) z t * (vertical U (x+v) y - vertical U x y)) / v) L ∧
      PowerLimit (Icc a b) P.α
        (fun v z t => project (W x) a b ((A.coefficients U.b).time x (x+v)) z t / v)
        (project (W x) a b L)) := by
  obtain ⟨σ,l,hσ,hl,hs⟩ := P.stopped
  obtain ⟨G,_,hg⟩ := P.at_reference h H
  refine ⟨σ,hσ,l,hl,P.termBound G,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro U hU I hi a b hab hj y hy hδ
  obtain ⟨W,hw⟩ := (P.limits U hU _ hi _ hj ordConnected_Icc y hy).1
  refine ⟨W,hw,?_⟩
  intro x hx
  obtain ⟨T,ht⟩ := hs U hU x (hi hx) y (hj hy)
  refine ⟨T,ht _ hj hy hδ,?_⟩
  intro τ hτ J L
  have hw' := hw.weight ordConnected_Icc hx
  have hd : ChainData P U T x y (Icc a b) (W x) J G l := by
    refine ⟨ht _ hj hy hδ,hy,isCompact_Icc,hw'.continuous,?_⟩
    intro n R
    exact hg U I _ y W hw hy x hx τ hτ n R (T.cut n)
  refine ⟨hd.term_bound,?_⟩
  intro hsum
  have he := hd.expansion hsum hU (hi hx) (hj.trans (inner_labels U)) hw'
  exact ⟨(hd.series_limit hsum).1,he,PowerLimit.projected
    (F := fun v => (A.coefficients U.b).time x (x+v))
    (c := fun v => vertical U (x+v) y - vertical U x y)
    he hw' hab P.interval (P.smaller.trans P.unit).le⟩

/-- For Lemma 13.3. Projected circuit estimates.
Use a smooth reference volume for all passages and keep the summability hypothesis explicit. -/
theorem oriented_projected (ho : A.Oriented) :
    ∃ (V : Volume M) (h : Reference A V), SmoothVolume.Smooth V ∧
      Nonempty (Parameters A) ∧ ∀ P : Parameters A, ∀ H : ℝ,
      (∀ l > 0,
        ∃ K > 0, ∀ U ∈ P.s, ∀ v t : ℝ, v < t → Icc v t ⊆ ball (0:ℝ) U.r →
        ∀ y ∈ Icc v t, ∀ c d : ℝ, c < d → Icc c d ⊆ ball (0:ℝ) U.r →
        ∀ x ∈ Icc c d, ∀ τ : ℝ, |τ| ≤ H →
        ∀ n (R : Slice U n P.r) (S : Itinerary A n), R.Tracks P.s S →
        R.I = Icc c d → Icc v t ⊆ R.J → l ≤ |coord S.f n d - coord S.f n c| →
        ∀ a ∈ Icc c d, ∀ b ∈ Icc c d, ∀ z ∈ Icc v t, ∀ u ∈ Icc v t,
        let J := fun i : ℕ => h.jac i (A.act τ (disk U.b (x,y)))
        let L := K*(d-c)*|coord S.f n b - coord S.f n a|^P.α*|u-z|^P.α
        let f := (A.coefficients U.b).time a b
        |project (rho S.g n y) v t f z u| ≤ L*(1+∑ i ∈ Finset.range (n+1), P.q^i * J i) ∧
        |f z u| ≤ L*(1+∑ i ∈ Finset.range (n+1), J i)) ∧
      (∃ σ > 0, ∃ l > 0, ∃ K > 0, ∀ U ∈ P.s, ∀ I ⊆ ball (0:ℝ) U.r,
        ∀ a b : ℝ, a < b → Icc a b ⊆ ball (0:ℝ) U.r →
        ∀ y ∈ Icc a b, Icc a b ⊆ ball y σ →
        ∃ W : ℝ → ℝ → ℝ, Limit P.s U I (Icc a b) y P.r P.D P.B P.q W ∧
        ∀ x ∈ I, ∃ T : Chain A, Stops P U T x (Icc a b) l ∧ ∀ τ : ℝ, |τ| ≤ H →
        let J := fun i : ℕ => h.jac i (A.act τ (disk U.b (x,y)))
        let L := T.linearPart U (W x) x y
        (∀ i : ℕ, ∀ z ∈ Icc a b, ‖T.adjusted (W x) y i x z‖ ≤ K * (P.q^i * J i)) ∧
        (Summable (fun i => P.q^i * J i) →
          TendstoUniformlyOn (fun m z => T.block (W x) y m (x,z)) (T.series (W x) x y)
            atTop (Icc a b) ∧
          PowerLimit (Icc a b) P.α
            (fun v z t => ((A.coefficients U.b).time x (x+v) z t -
              ell (W x) z t * (vertical U (x+v) y - vertical U x y)) / v) L ∧
          PowerLimit (Icc a b) P.α
            (fun v z t => project (W x) a b ((A.coefficients U.b).time x (x+v)) z t / v)
            (project (W x) a b L))) := by
  obtain ⟨V,h,hs,_⟩ := preferred_reference ho
  exact ⟨V,h,hs,parameters A,fun P H =>
    ⟨fun _ hl => P.finite_bounds h H hl,P.projected_limit h H⟩⟩

end Flows.Anosov.Relative
