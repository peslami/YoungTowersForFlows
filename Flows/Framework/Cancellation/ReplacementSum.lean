module

public import Flows.Framework.Cancellation.PairInput

/-! # Summed cost of the common replacements -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
open ProbabilityTheory
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {α r : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω} [IsFiniteMeasure π₀]
    {p : Ω → (X × X) × (ℕ → ι)} {Λ : Ω → ℝ}
    {η β t γ₁ : ℝ}

open Boxes
variable {G : Boxes.Data X Y} {b ρ σ A : ℝ} {k : ℕ}
    {q : Measure ((X × X) × (ℕ → ι))}

/-- Sum of all replacement errors.
Apply the two endpoint estimates to the same retained
family and sum against the weighted width envelope. -/
theorem replacement_sum (hb : b < 1) (hd : 0 ≤ D) (hβ : 0 < β) (hl : 0 ≤ L)
    (he : 0 < η) (he' : η ≤ 1) (hγ : η < γ₁) :
    ∃ δ θ κ K : ℝ, 0 < δ ∧ 0 < θ ∧ θ < 1 ∧ 0 < κ ∧ κ < 1 ∧ 0 ≤ K ∧
    ∀ {G : Boxes.Data X Y} {Z : Set X} {weights : Set (X → ℝ≥0∞)}
      {α r ρ t C γ R : ℝ} {π₀ : Measure Ω} [IsFiniteMeasure π₀]
      {p : Ω → (X × X) × (ℕ → ι)} {Λ : Ω → ℝ}
      (h : Geometry T.ν V.stableMeasure Z weights D α r G)
      (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ),
      H.C * ε.val ≤ δ → 0 < r → 0 ≤ ρ → ρ ≤ t → r^(1+β/2) ≤ t → t ≤ 1 →
      V.PairInput G D b β r ρ L γ₁ (V.weightedBase (fun x => ENNReal.ofReal (H.w ε x))) π₀ p Λ →
      ∀ {v : X → ℝ → ℝ}, EntryEstimates T v γ C r → 0 ≤ C →
      ∀ start i n : ℕ, start ≤ i → (i : ℝ) ≤ Real.log (1/r) →
      ∀ S : Set Ω, MeasurableSet S → 0 < R → (∀ z ∈ S, Λ z ≤ R) →
      let m := V.weightedBase (fun x => ENNReal.ofReal (H.w ε x))
      let W := fun j => V.entryDifference (V.symbolicBoxes G) v n j η t
      let hg := V.symbolic_geometry h
      let q := V.pairEvolution hg ((π₀.restrict S).map p) start
      ∑ k ∈ Finset.Ico start i, V.replacementCost hg (q k) (W (i-k-1)) ≤
        K*κ^start*widthEnvelope θ (fun j => V.entryWidth m (V.symbolicBoxes G) v n j η) i := by
  obtain ⟨A,σ,hA,hσ,hσ',hp⟩ := V.partner_sum (Ω := Ω) hb hd hβ
  obtain ⟨J,hJ,hj⟩ := V.density_width
  have ht := T.distortion.factor
  obtain ⟨δ,θ,κ,K,hδ,hθ,hθ',hκ,hκ',hK,hs⟩ :=
    replacement_tail (Real.rpow_pos_of_pos ht T.ζ)
      (Real.rpow_lt_one ht.le T.distortion.strict T.distortion.exponent)
      (Real.rpow_pos_of_pos hσ η) (Real.rpow_lt_one hσ.le hσ' he)
      hA hJ hl hγ
  refine ⟨δ,θ,κ,K,hδ,hθ,hθ',hκ,hκ',hK,?_⟩
  intro G Z weights α r ρ t C γ R π₀ hfin p Λ h H ε hε hr hρ hρ' hu hu' hi
    v hv hc start i n hsi hil S hS hR hL m W hg q
  let _ : IsFiniteMeasure m := (V.weightedBase_visit H ⟨ε,rfl⟩).1
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) hu
  have hw (j) : 0 ≤ V.entryWidth m (V.symbolicBoxes G) v n j η :=
    (Real.sqrt_nonneg _).trans
      (((V.entryWidth_bounds (m := m) hg hv hc hr he.le he' n j).2 t ⟨ht₀,hu'⟩).2)
  refine hs hε _ _ hw start i hsi ?_
  intro k hk hk'
  have hx := (hp h H ε hr hρ hρ' hu hu' hi.measurable hi.factor hi.lower hl hi.tests hi.tail
    hv hc hr he he' hγ start k n (i-k-1) hk ((Nat.cast_le.mpr hk'.le).trans hil) S hS hR hL).2
  have hy (j : Bool) := (hj h H ε j (hi.tests S hS R hL) hl (hi.endpoints S j)
    hv hc hr he.le he' ⟨ht₀,hu'⟩ start k n (i-k-1)).2
  exact add_le_add hx (add_le_add (hy false) (hy true))

end
end Flows.Framework.YoungStructure.Realization
