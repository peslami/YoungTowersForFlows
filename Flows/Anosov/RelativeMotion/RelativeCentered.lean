module

public import Flows.Anosov.RelativeMotion.RelativeChain

/-! # A common initial sequence of disks -/

@[expose] public section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Box A} {p q : M} {δ : ℝ} {T S : Chain A} {m : ℕ}

/-- Centered chain.
Require a uniform margin in every change of charts. -/
structure Chain.Centered (T : Chain A) (P : Parameters A) (p : M) (δ : ℝ) : Prop where
  boxes : ∀ i, T.W i ∈ P.s
  core : ∀ i : ℕ, A.act i p ∈ (T.W i).core
  margin : ∀ i : ℕ, ∀ q ∈ ball (A.act i p) δ,
    q ∈ (T.W i).outerBox ∧ (T.W i).b q ∈ ball (T.center i) (T.radius i)

/-- Agreement.
Compare centers, radii and disks through a fixed step. -/
structure Chain.Agree (T S : Chain A) (m : ℕ) : Prop where
  boxes : ∀ i ≤ m, T.W i = S.W i
  centers : ∀ i < m, T.center i = S.center i

/-- Following the orbit.
Use the uniform margin on the given segment. -/
theorem Chain.Centered.follows (h : T.Centered P p δ) {n : ℕ}
    (hq : ∀ i ≤ n, dist (A.act i q) (A.act i p) < δ) :
    (T.cut n).follows q :=
  ⟨fun i hi => (h.margin i _ (hq i hi)).1,
    fun i hi => (h.margin i _ (hq i hi.le)).2⟩

/-- Uniform choice.
Take the minimum margin over the finite atlas. -/
theorem Parameters.centered (P : Parameters A) :
    ∃ δ > 0, ∀ p : M, ∀ W : ℕ → Box A, (∀ i, W i ∈ P.s) →
      (∀ i : ℕ, A.act i p ∈ (W i).core) → ∃ T : Chain A, T.W = W ∧ T.Centered P p δ := by
  classical
  choose d hd h using fun U V : Box A => Box.overlap_radius U V
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image (P.s ×ˢ P.s)
    (fun v => d v.1 v.2) (P.nonempty.product P.nonempty)
  refine ⟨d a.1 a.2,hd _ _,?_⟩
  intro p W hw hp
  have hq (i : ℕ) : A.act 1 (A.act i p) ∈ (W (i+1)).core := by
    rw [A.add,add_comm (1:ℝ)]
    simpa only [Nat.cast_succ] using hp (i+1)
  choose z r ho hb using fun i => h (W i) (W (i+1)) _ (hp i) (hq i)
  refine ⟨⟨W,z,r,ho⟩,rfl,hw,hp,?_⟩
  exact fun i q hq => hb i q (ball_subset_ball
    (ha (W i,W (i+1)) (Finset.mem_product.mpr ⟨hw i,hw (i+1)⟩)) hq)

/-- Preservation of initial disks.
Splice the original chain with the continuation at a nearby point. -/
theorem Chain.Centered.keep (h : T.Centered P p δ) (hδ : 0 < δ)
    (hs : S.Centered P q δ) (hw : ∀ i ≤ m, T.W i = S.W i)
    (hq : ∀ i ≤ m, dist (A.act i q) (A.act i p) < δ/2) :
    ∃ D : Chain A, T.Agree D m ∧ D.Centered P q (δ/2) := by
  let z := fun i => if i < m then T.center i else S.center i
  let r := fun i => if i < m then T.radius i else S.radius i
  have ho (i : ℕ) : ball (z i) (r i) ⊆ domain A (S.W i).b (S.W (i+1)).b 1 := by
    by_cases hi : i < m
    · rw [← hw i hi.le,← hw (i+1) hi]
      simpa only [z,r,ite_eq_left hi] using T.overlap i
    simpa only [z,r,ite_eq_right hi] using S.overlap i
  refine ⟨⟨S.W,z,r,ho⟩,⟨hw,fun i hi => (ite_eq_left hi).symm⟩,hs.boxes,hs.core,?_⟩
  intro i u hu
  change u ∈ (S.W i).outerBox ∧ (S.W i).b u ∈ ball (z i) (r i)
  by_cases hi : i < m
  · have ht : u ∈ ball (A.act i p) δ := mem_ball.mpr
      ((dist_triangle _ _ _).trans_lt
        ((add_lt_add (mem_ball.mp hu) (hq i hi.le)).trans_eq (add_halves δ)))
    rw [← hw i hi.le]
    simpa only [z,r,ite_eq_left hi] using h.margin i _ ht
  simpa only [z,r,ite_eq_right hi] using hs.margin i u (ball_subset_ball (half_lt_self hδ).le hu)

end Flows.Anosov.Relative
