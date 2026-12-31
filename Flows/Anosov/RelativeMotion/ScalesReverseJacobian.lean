module

public import Flows.Anosov.Visits.RelativeReverse
public import Flows.Anosov.Passages.PassageTracked
public import Flows.Anosov.Visits.PassageCocycle

/-! # Spatial Jacobians under reversal -/

@[expose] public section
open Real Set
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {n k : ℕ}

/-- Reversed reference volume.
Use the original nonvanishing continuous volume. -/
theorem reverse_reference (h : Reference A V) : Reference A.backward V :=
  ⟨h.nonzero,h.continuous⟩

/-- Jacobian ratio.
Start the reversed orbit at the terminal point. -/
theorem reverse_jacobian (h : Reference A V) (p : M) (hk : k ≤ n) :
    (reverse_reference h).jac k (A.act n p) = h.jac (n-k:ℕ) p / h.jac n p := by
  apply (eq_div_iff (h.jac_pos _ _).ne').mpr
  have hj : (reverse_reference h).jac k (A.act n p) =
      h.jac (-(k:ℝ)) (A.act n p) := (reverse_reference h).jac_eq (h.jac_spec _ _)
  rw [hj,← h.jac_add,Nat.cast_sub hk,sub_eq_add_neg,add_comm]

/-- Terminal shift.
Combine the initial and arrival phases. -/
theorem terminal_shift {r x y τ T : ℝ} {U : Box A} {s : Finset (Box A)}
    {R : Slice U n r} {S : Itinerary A n} (hS : R.Tracks s S)
    (hx : x ∈ R.I) (hy : y ∈ R.J) (ht : |τ| ≤ T) :
    ∃ σ : ℝ, |σ| ≤ 2 + T ∧
      A.backward.act σ (disk (S.W n).b (coord S.f n x,coord S.g n y)) =
        A.act n (A.act τ (disk U.b (x,y))) := by
  obtain ⟨hW,_,_,_,hp⟩ := hS
  obtain ⟨hf,he⟩ := (hp x hx y hy).2.2
  let p := A.act n (disk U.b (x,y))
  let b := (S.W n).b
  have hu : p ∈ (S.W n).outerBox := hf.1 _ le_rfl
  have hc : (b p).1 = (coord S.f n x,coord S.g n y) := by
    have hh := S.read hf le_rfl
    rwa [hW,he] at hh
  have hd : A.act (b p).2 (disk b (b p).1) = p :=
    ((S.W n).adapted.2.2.2.1 _ _ (b.map_source hu.1)).symm.trans (b.left_inv hu.1)
  refine ⟨-((b p).2 + τ),?_,?_⟩
  · rw [abs_neg]
    exact (abs_add_le _ _).trans (add_le_add ((S.W n).in_disk hu).2 ht)
  rw [← hc,backward_act,neg_neg,add_comm (b p).2,← A.add,hd]
  change A.act τ (A.act n _) = _
  rw [A.add,A.add,add_comm]

/-- Terminal growth.
Convert forward ratios into reversed Jacobian estimates. -/
theorem terminal_growth (h : Reference A V) {r x y τ T C δ : ℝ} {U : Box A}
    {s : Finset (Box A)} {R : Slice U n r} {S : Itinerary A n} (hS : R.Tracks s S)
    (hx : x ∈ R.I) (hy : y ∈ R.J) (ht : |τ| ≤ T)
    (hg : let p := A.act τ (disk U.b (x,y))
          ∀ i : ℕ, i ≤ n → h.jac i p / h.jac n p ≤ C * exp (2*δ*(n-i:ℕ))) :
    ∃ σ : ℝ, |σ| ≤ 2 + T ∧ ∀ k : ℕ, k ≤ n →
      (reverse_reference h).jac k
        (A.backward.act σ (disk (S.W n).b (coord S.f n x,coord S.g n y))) ≤
        C * exp (2*δ*k) := by
  obtain ⟨σ,hσ,he⟩ := terminal_shift hS hx hy ht
  refine ⟨σ,hσ,?_⟩
  intro k hk
  have hj := hg (n-k) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hk] at hj
  rw [he,reverse_jacobian h _ hk]
  exact hj

end Flows.Anosov.Scales
