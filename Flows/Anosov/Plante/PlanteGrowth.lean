module

public import Flows.Anosov.Plante.PlanteCount

/-! # Growth under a fixed shift of the return index -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {a : Axis} {x y z : G.level 0}

/-- Finite square cover.
Select a reference square and finitely many squares covering the section. -/
structure Cover (G : F.Integral) where
  base : G.Square
  pieces : Finset G.Square
  full : ∀ x : G.level 0, ∃ Q ∈ pieces, x ∈ Q.core

section
open Cover
variable (B : G.Cover)

/-- Choice of cover.
Use the finite open cover by squares. -/
theorem Cover.exists_cover (G : F.Integral) : Nonempty G.Cover := by
  obtain ⟨p,hp⟩ := G.inhabited
  obtain ⟨Q,_⟩ := Square.nearby (⟨p,hp⟩ : G.level 0)
  obtain ⟨s,h⟩ := Square.covers G
  exact ⟨⟨Q,s,h⟩⟩

/-- Total count.
Add one to the sum of counts over the finite cover. -/
def Cover.total (a : Axis) (n : ℕ) := 1 + ∑ Q ∈ B.pieces, B.base.count Q a n univ

/-- Positivity of the total.
Use the constant term in the definition. -/
theorem Cover.total_positive (a : Axis) (n : ℕ) : 0 < B.total a n := by
  unfold total
  omega

/-- Single square estimate.
Retain one term in the sum. -/
theorem Cover.total_ge {Q : G.Square} (hQ : Q ∈ B.pieces) (a : Axis) (n : ℕ) :
    B.base.count Q a n univ ≤ B.total a n :=
  (Finset.single_le_sum (f := fun R => B.base.count R a n univ)
    (fun _ _ => Nat.zero_le _) hQ).trans (Nat.le_add_left _ _)

/-- Local estimate after a shift.
Compare nearby labels in one target square. -/
theorem Cover.local_bound (a : Axis) (Q : G.Square) (k : ℕ) (hx : x ∈ Q.region) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ n : ℕ, B.base.count Q a (n+k) U ≤ B.total a n := by
  let f := G.moveInt (a.step k)
  obtain ⟨R,hR,hy⟩ := B.full (f x)
  have hx' : G.moveInt (-(a.step k)) (f x) ∈ Q.d.chart.source := by
    unfold f
    rw [moveInt_add,neg_add_cancel,moveInt_zero]
    exact hx.1
  obtain ⟨V,hV,h⟩ := R.d.local_pairs Q.d a (-(a.step k)) (R.core_sub hy).1 hx'
  obtain ⟨U,hU,ho,hu⟩ := _root_.mem_nhds_iff.mp ((G.moveInt_continuous
    (a.step k)).continuousAt (x := x) (inter_mem (R.opened.mem_nhds hy) hV))
  refine ⟨U,ho,hu,fun n => le_trans ?_ (B.total_ge hR a n)⟩
  apply B.base.count_le Q R a n k
  · intro u _ v _ hu hv he
    have hh := h _ (hU hu).2 _ (hU hv).2 he
    simpa only [f,moveInt_add,neg_add_cancel,moveInt_zero,Square.coord] using hh
  exact fun _ hm => ⟨R.core_sub (hU hm.2).1,mem_univ _⟩

/-- Estimate on an arbitrary square.
Sum the local bounds over a finite subcover. -/
theorem Cover.bound (a : Axis) (Q : G.Square) (k : ℕ) :
    ∃ D : ℕ, ∀ n, B.base.count Q a (n+k) univ ≤ D * B.total a n := by
  choose U ho hx hU using fun x : Q.region => B.local_bound a Q k x.property
  obtain ⟨t,ht⟩ := Q.compact.elim_finite_subcover U ho
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩)
  refine ⟨t.card,fun n => (B.base.count_cover Q a _ t U ht).trans ?_⟩
  simpa using (Finset.sum_le_sum (s := t) (fun x _ => hU x n))

/-- Growth over a fixed number of iterates.
Sum the comparison constants for the covering squares. -/
theorem Cover.growth (a : Axis) (k : ℕ) :
    ∃ D : ℕ, ∀ n, B.total a (n+k) ≤ D * B.total a n := by
  choose D hD using fun Q => B.bound a Q k
  refine ⟨1 + ∑ Q ∈ B.pieces, D Q,fun n => ?_⟩
  rw [add_mul,one_mul,Finset.sum_mul]
  exact add_le_add (B.total_positive a n) (Finset.sum_le_sum fun Q _ => hD Q n)

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
