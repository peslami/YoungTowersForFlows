module

public import Flows.Anosov.Passages.PassageHorizontal

/-! # Width estimates at intermediate times -/

@[expose] public section
open Set Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {n i : ℕ} {I J : Set ℝ} {r : ℝ}

/-- Strong arcs spanning both label intervals.
Measure unstable lengths at the final time and stable lengths at the initial time. -/
structure Spans (S : Itinerary A n) (I J : Set ℝ) (r : ℝ) : Prop where
  unstable : ∀ x ∈ I, ∀ u ∈ I, ∃ (p q : M) (γ : ℝ → M), S.follows p ∧ S.follows q ∧
    ((S.W 0).b p).1.1 = x ∧ ((S.W 0).b q).1.1 = u ∧
    Tangent A.unstable γ ∧ γ 0 = A.act n p ∧ γ 1 = A.act n q ∧ length A γ ≤ ENNReal.ofReal r
  stable : ∀ y ∈ J, ∀ v ∈ J, ∃ (p q : M) (γ : ℝ → M), S.follows p ∧ S.follows q ∧
    ((S.W 0).b p).1.2 = y ∧ ((S.W 0).b q).1.2 = v ∧
    Tangent A.stable γ ∧ γ 0 = p ∧ γ 1 = q ∧ length A γ ≤ ENNReal.ofReal r

/-- Decay of coordinate widths.
Use contraction of endpoint distances and the common Lipschitz constant. -/
theorem widths (s : Finset (Box A)) (hn : s.Nonempty) :
    ∃ C ν : ℝ, 0 ≤ C ∧ 0 < ν ∧ ∀ n (S : Itinerary A n), (∀ i ≤ n, S.W i ∈ s) →
      ∀ I J r, 0 ≤ r → Spans S I J r → ∀ i ≤ n,
      (∀ x ∈ I, ∀ u ∈ I, dist (coord S.f i x) (coord S.f i u) ≤ C*r * exp (-ν*((n-i:ℕ):ℝ))) ∧
      (∀ y ∈ J, ∀ v ∈ J, dist (coord S.g i y) (coord S.g i v) ≤ C*r * exp (-ν*(i:ℝ))) := by
  obtain ⟨K,ν,hK,hν,h⟩ := Plante.rates A
  obtain ⟨L,hL,hl⟩ := Box.horizontal s hn
  refine ⟨L*K,ν,by positivity,hν,?_⟩
  intro n S hw I J r hr hs i hi
  have hb (p q : M) (hp : S.follows p) (hq : S.follows q) :=
    hl (S.W i) (hw i hi) _ (hp.1 i hi) _ (hq.1 i hi)
  constructor
  · intro x hx u hu
    obtain ⟨p,q,γ,hp,hq,hx',hu',hg,ha,hb',he⟩ := hs.unstable x hx u hu
    have hd := hg.distance (h ((n-i:ℕ):ℝ) (Nat.cast_nonneg _)).2 hr he
    rw [ha,hb',A.add,A.add, Nat.cast_sub hi,neg_sub,sub_add_cancel] at hd
    have hv := (hb p q hp hq).1
    rw [S.read hp hi,S.read hq hi,hx',hu'] at hv
    rw [Nat.cast_sub hi]
    exact hv.trans ((mul_le_mul_of_nonneg_left hd hL).trans_eq (by ring))
  intro y hy v hv
  obtain ⟨p,q,γ,hp,hq,hy',hv',hg,ha,hb',he⟩ := hs.stable y hy v hv
  have hd := hg.distance (h i (Nat.cast_nonneg _)).1 hr he
  rw [ha,hb'] at hd
  have hu := (hb p q hp hq).2
  rw [S.read hp hi,S.read hq hi,hy',hv'] at hu
  exact hu.trans ((mul_le_mul_of_nonneg_left hd hL).trans_eq (by ring))

end Flows.Anosov.Passage
