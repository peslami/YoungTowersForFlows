module

public import Flows.Anosov.Visits.VisitsSmall
public import Flows.Anosov.Passages.PassageObservation
public import Flows.Anosov.Geometry.HeightsNeighborhood

/-! # Bounded variation on complementary plaques -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open Flow Metric
variable {b : Chart M} {z : ℝ × ℝ} {r K α ρ : ℝ} {D : Set Coordinates}

/-- Past factor.
End the first orbit integral at the given point. -/
def past (A : Flow M) (F : M → ℝ) (ρ t : ℝ) (p : M) :=
  exp (ρ * total A F t (A.act (-t) p))

/-- Future factor.
Start the second orbit integral at the same point. -/
def future (A : Flow M) (F : M → ℝ) (ρ u : ℝ) (p : M) :=
  exp (ρ * total A F u p)

/-- Variation on complementary plaques.
Fix the second label for the past and the first label for the future. -/
def Variation (b : Chart M) (D : Set Coordinates) (K : ℝ) (P Q : M → ℝ) :=
  ∀ p ∈ D, ∀ q ∈ D,
    (q.1.2 = p.1.2 → P (b.symm p) ≤ K * P (b.symm q)) ∧
    (q.1.1 = p.1.1 → Q (b.symm p) ≤ K * Q (b.symm q))

/-- Multiplicative comparison.
Exponentiate the bounded difference at an exponent up to one. -/
theorem factor {a d : ℝ} (hr : ρ ∈ Ioc (0:ℝ) 1) (h : |a - d| ≤ B) :
    exp (ρ*a) ≤ exp B * exp (ρ*d) := by
  rw [← exp_add,exp_le_exp]
  have h' : ρ * (a-d) ≤ B :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hr.1.le).trans
      (mul_le_of_le_one_left ((abs_nonneg _).trans h) hr.2)
  linarith

/-- Uniform plaque variation.
Compare strong lifts after bounded time shifts in the adapted chart. -/
theorem variation (hF : Framework.HolderControl F α B) (ha : 0 < α) (hb : A.Adapted b)
    (N : Heights.Neighborhood A b z r)
    (hd : D ⊆ b.target) (hs : MapsTo Prod.fst D (ball z N.ρ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ ρ ∈ Ioc (0:ℝ) 1, ∀ t, 0 ≤ t → ∀ u, 0 ≤ u →
      Variation b D K (past A F ρ t) (future A F ρ u) := by
  obtain ⟨a,d,H,_,_,hH,he⟩ := hb.1
  have hh (p : Coordinates) (hp : p ∈ D) : |p.2| ≤ H := by
    have h := hd hp
    rw [he] at h
    exact (abs_lt.mpr h.2).le
  obtain ⟨C,hC⟩ := Passage.linked A hF ha (N.ε+H)
  refine ⟨exp C,exp_pos _,?_⟩
  intro ρ hr t ht u hu p hp q hq
  obtain ⟨hl,hτ⟩ := N.lifts _ (hs hp) _ (hs hq)
  let τ := A.advance b p.1 q.1 0
  have hp' : |-p.2| ≤ N.ε+H := by rw [abs_neg]; exact (hh p hp).trans (le_add_of_nonneg_left N.height.le)
  have hq' : |τ-q.2| ≤ N.ε+H :=
    (abs_sub _ _).trans (add_le_add hτ.le (hh q hq))
  have h₁ : A.act (-p.2) (b.symm p) = b.symm (p.1,0) := by
    rw [hb.2.2.2.1 p.1 p.2 (hd hp),A.add,neg_add_cancel,A.zero]
  have h₂ : A.act (τ-q.2) (b.symm q) = b.symm (q.1,τ) := by
    rw [hb.2.2.2.1 q.1 q.2 (hd hq),hb.2.2.2.1 q.1 τ (N.control _ (hs hq) _ (hs hq) _ hτ).1,
      A.add,sub_add_cancel]
  constructor
  · intro hy
    apply factor hr
    apply hC t ht
    refine ⟨b,p.1,q.1,0,-p.2,τ-q.2,hb,hl,hp',hq',Or.inr ⟨hy,?_,?_⟩⟩
    · rw [A.add,A.add,show t + -p.2 + -t = -p.2 by ring,h₁]
    · rw [A.add,A.add,show t + (τ-q.2) + -t = τ-q.2 by ring,h₂]
  intro hx
  apply factor hr
  apply hC u hu
  exact ⟨b,p.1,q.1,0,-p.2,τ-q.2,hb,hl,hp',hq',Or.inl ⟨hx,h₁,h₂⟩⟩


end Flows.Anosov.Visits
