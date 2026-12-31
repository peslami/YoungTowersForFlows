module

public import Flows.Anosov.Passages.PassageDerivative
public import Flows.Anosov.Passages.PassagePositive

/-! # Unit-time steps in coordinate balls -/

@[expose] public section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {n i : ℕ} {z : Coordinates}

/-- Itinerary in a family of boxes.
Specify each domain of a unit step by a ball about its reference point. -/
structure Itinerary (A : Flow M) (n : ℕ) where
  W : ℕ → Box A
  center : ℕ → Coordinates
  radius : ℕ → ℝ
  overlap : ∀ i < n, ball (center i) (radius i) ⊆ domain A (W i).b (W (i+1)).b 1

section
open Itinerary
variable (S : Itinerary A n)

/-- First coordinate step.
Restrict the first projected coordinate along a line through the center. -/
def Itinerary.f (i : ℕ) := firstMap A (S.W i).b (S.W (i+1)).b 1 (S.center i)
/-- Second coordinate step.
Restrict the second projected coordinate along the other coordinate line. -/
def Itinerary.g (i : ℕ) := secondMap A (S.W i).b (S.W (i+1)).b 1 (S.center i)

/-- Separate coordinate formulas.
Apply the product representation in each ball. -/
theorem Itinerary.step (hi : i < n) (hz : z ∈ ball (S.center i) (S.radius i)) :
    (flight A (S.W i).b (S.W (i+1)).b 1 z).1 = (S.f i z.1.1,S.g i z.1.2) := by
  have he {v : Coordinates} (hv : v ∈ ball (S.center i) (S.radius i)) :=
    labels (S.W i).adapted (S.W (i+1)).adapted (convex_ball _ _) (S.overlap i hi) hz hv
  have hr := dist_nonneg.trans_lt (mem_ball.mp hz)
  have hw := mem_ball.mp hz
  rw [Prod.dist_eq,Prod.dist_eq] at hw
  obtain ⟨hx,hy⟩ := max_lt_iff.mp (max_lt_iff.mp hw).1
  have hu : ((z.1.1,(S.center i).1.2),(S.center i).2) ∈ ball (S.center i) (S.radius i) := by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq,dist_self,dist_self]
    exact max_lt (max_lt hx hr) hr
  have hv : (((S.center i).1.1,z.1.2),(S.center i).2) ∈ ball (S.center i) (S.radius i) := by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq,dist_self,dist_self]
    exact max_lt (max_lt hr hy) hr
  exact Prod.ext ((he hu).1 rfl) ((he hv).2 rfl)

/-- Following an itinerary.
Require membership in the prescribed boxes and step domains. -/
def Itinerary.follows (p : M) : Prop :=
  (∀ i ≤ n, A.act i p ∈ (S.W i).outerBox) ∧
  (∀ i < n, (S.W i).b (A.act i p) ∈ ball (S.center i) (S.radius i))

/-- Iteration of the coordinate formulas.
Compose the horizontal coordinates along the orbit. -/
theorem Itinerary.iterate {p : M} (hp : S.follows p) (hi : i ≤ n) :
    ∀ᶠ w in 𝓝 ((S.W 0).b p), (flight A (S.W 0).b (S.W i).b i w).1 =
      (coord S.f i w.1.1,coord S.g i w.1.2) := by
  have h₀ := (hp.1 0 (Nat.zero_le _)).1
  rw [Nat.cast_zero,A.zero] at h₀
  induction i with
  | zero =>
    filter_upwards [(S.W 0).b.open_target.mem_nhds ((S.W 0).b.map_source h₀)] with w hw
    simp only [flight,Function.comp_apply,Nat.cast_zero,A.zero,(S.W 0).b.right_inv hw,
      coord,id_eq]
  | succ i ih =>
    have hd : (S.W 0).b p ∈ domain A (S.W 0).b (S.W i).b i := by
      refine ⟨(S.W 0).b.map_source h₀,?_⟩
      change A.act i ((S.W 0).b.symm ((S.W 0).b p)) ∈ (S.W i).b.source
      rw [(S.W 0).b.left_inv h₀]
      exact (hp.1 i (Nat.le_of_succ_le hi)).1
    have ht := (flight_diff (S.W 0).adapted (S.W i).adapted hd).continuousAt
    have hb : flight A (S.W 0).b (S.W i).b i ((S.W 0).b p) ∈
        ball (S.center i) (S.radius i) := by
      simpa only [flight,Function.comp_apply,(S.W 0).b.left_inv h₀] using hp.2 i hi
    filter_upwards [ih (Nat.le_of_succ_le hi), ht.eventually (isOpen_ball.eventually_mem hb),
      (open_domain _ _ _ _).mem_nhds hd] with w hw hg hu
    have hs := S.step hi hg
    have hq : A.act i ((S.W 0).b.symm w) ∈ (S.W i).b.source := hu.2
    rw [coord,coord,Function.comp_apply,Function.comp_apply]
    simp only [hw] at hs
    simp only [flight,Function.comp_apply,(S.W i).b.left_inv hq,A.add,
      Nat.cast_succ,add_comm (i:ℝ) 1] at hs ⊢
    exact hs

end
end Flows.Anosov.Passage
