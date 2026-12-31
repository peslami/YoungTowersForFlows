module

public import Flows.Framework.Cancellation.SeparationCost

/-! # Geometric estimates for the measures of continuing pairs -/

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
variable {G : Boxes.Data X Y} {b : ℝ} {q : Measure ((X × X) × (ℕ → ι))}

section
variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    {m : Measure A} {P : A → Prop} {Q : E → Prop}

/-- Measurable consequences.
For a geometric condition without a measurability hypothesis,
test every measurable set containing the admissible points. -/
def FullTests (m : Measure A) (P : A → Prop) : Prop :=
  ∀ S : Set A, MeasurableSet S → (∀ x, P x → x ∈ S) → ∀ᵐ x ∂m, x ∈ S

/-- Transport of tests.
Pull the target set back by the measurable map. -/
theorem FullTests.map (hm : FullTests m P) {f : A → E} (hf : Measurable f)
    (h : ∀ x, P x → Q (f x)) : FullTests (m.map f) Q := by
  intro S hs he
  apply (ae_map_iff hf.aemeasurable hs).mpr
  exact hm _ (hs.preimage hf) fun x hx => he _ (h x hx)

/-- Tests under successive integration.
The set of first variables for which the section of the
complement has measure zero is measurable. -/
theorem FullTests.compProd [SFinite m] (hm : FullTests m P) {κ : Kernel A E}
    [IsSFiniteKernel κ] {R : A × E → Prop}
    (h : ∀ x, P x → ∀ᵐ y ∂κ x, R (x,y)) : FullTests (m.compProd κ) R := by
  intro S hs he
  apply (Measure.ae_compProd_iff hs).mpr
  apply hm {x | κ x (Prod.mk x ⁻¹' Sᶜ) = 0}
    ((Kernel.measurable_kernel_prodMk_left (κ := κ) hs.compl) (measurableSet_singleton 0))
  intro x hx
  exact ae_iff.mp ((h x hx).mono fun y hy => he _ hy)
end

/-- Reachable pair.
Keep a finite segment as a witness for the depth, with an
initial gauge bound common to the prescribed factor band. -/
def ReachablePair (G : Boxes.Data X Y) (D b β r R : ℝ) (k : ℕ)
    (p : (X × X) × (ℕ → ι)) : Prop :=
  Follows T.B V.stableMeasure G D b β r p.1.1 p.1.2 ∧
  ∃ l l' s u, V.PairSegment G D b β r k l l' s u ∧
    G.gauge (l 0) (l' 0) (V.π (s 0)) ≤ ENNReal.ofReal R ∧ ((l k,l' k),s k) = p

variable {V : T.Realization} {k : ℕ} {p : (X × X) × (ℕ → ι)}

/-- Initial pair.
Constant sequences suffice at depth zero. -/
theorem reachable_zero (hf : Follows T.B V.stableMeasure G D b β r p.1.1 p.1.2)
    (hy : V.PairReady G D b β r p.1.1 p.1.2 p.2)
    (hg : G.gauge p.1.1 p.1.2 (V.π p.2) ≤ ENNReal.ofReal R) :
    V.ReachablePair G D b β r R 0 p :=
  ⟨hf,fun _ => p.1.1,fun _ => p.1.2,fun _ => p.2,fun _ => p.2,
    ⟨hy,by simp,by simp,by simp,by simp⟩,hg,rfl⟩

/-- Current past of a reachable pair.
Read the last entry of the segment. -/
theorem ReachablePair.ready (h : V.ReachablePair G D b β r R k p) :
    V.PairReady G D b β r p.1.1 p.1.2 p.2 := by
  obtain ⟨_,l,l',s,u,hs,_,rfl⟩ := h
  exact hs.ready le_rfl

/-- Appending a permitted return.
Extend the segment by the new inverse images and record
the chosen past at the preceding depth. -/
theorem ReachablePair.next (h : V.ReachablePair G D b β r R k p) {y : ℕ → ι}
    (hy : V.PairStep G D b β r p.1.1 p.1.2 p.2 y) :
    V.ReachablePair G D b β r R (k+1) (pairBack T (p.1,y)) := by
  obtain ⟨_,l,l',s,u,hs,hg,rfl⟩ := h
  refine ⟨hy.follows,update l (k+1) (T.B.inverse (y 0) (l k)),
    update l' (k+1) (T.B.inverse (y 0) (l' k)),update s (k+1) (tail y),
    update u k y,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · simpa using hs.initial
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with he|rfl
    · simpa [update_of_ne hj.ne,update_of_ne he.ne] using hs.step j he
    · simpa using hy
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with he|rfl
    · simpa [update_of_ne hj.ne,update_of_ne he.ne,update_of_ne (Nat.succ_lt_succ he).ne]
        using hs.first j he
    · simp
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with he|rfl
    · simpa [update_of_ne hj.ne,update_of_ne he.ne,update_of_ne (Nat.succ_lt_succ he).ne]
        using hs.second j he
    · simp
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with he|rfl
    · simpa [update_of_ne he.ne,update_of_ne (Nat.succ_lt_succ he).ne] using hs.past j he
    · simp
  · simpa using hg
  · simp [pairBack]

/-- Reachability tests along the evolution.
Before the first replacement the past stays unchanged.
Thereafter apply the section test to each common transition. -/
theorem reachable_evolution [IsFiniteMeasure q]
    (h : Geometry T.ν V.stableMeasure Z weights D α r G)
    (hq : FullTests q (V.ReachablePair G D b β r R 0)) (start k : ℕ) :
    FullTests (V.pairEvolution (V.symbolic_geometry h) q start k)
      (V.ReachablePair G D b β r R k) := by
  induction k with
  | zero => exact hq
  | succ k ih =>
    let _ := V.pairEvolution_finite (V.symbolic_geometry h) q start k
    rw [pairEvolution]
    split
    · exact ih.map (measurable_pairBack T) fun _ hp => hp.next (hp.ready.keep hp.1)
    · have he := ih.compProd (κ := V.pairKernel (V.symbolic_geometry h))
        (R := fun z => V.ReachablePair G D b β r R (k+1) (pairBack T (replacedPair z)))
        (fun p hp => (V.pairChoice_step h hp.1 hp.ready).mono fun y hy => hp.next hy)
      rw [Measure.map_map (measurable_pairBack T) measurable_replacedPair]
      exact he.map ((measurable_pairBack T).comp measurable_replacedPair) fun _ hx => hx

end
end Flows.Framework.YoungStructure.Realization
