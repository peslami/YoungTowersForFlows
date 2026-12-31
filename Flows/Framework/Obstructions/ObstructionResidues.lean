module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Complete blocks and residual return counts -/

@[expose] public section
namespace Flows.Framework.YoungStructure.Obstruction
variable {g : ℕ → ℂ} {k : ℕ}

/-- Restoring the term without a return. -/
theorem summable_cons (h : Summable fun n => g (n+1)) : Summable g :=
  (summable_nat_add_iff 1).mp h

/-- Grouping by the residual count.
Reindex the absolutely convergent series by the remainder and quotient. -/
theorem residues (hk : 0 < k) (h : Summable g) :
    (∑' n, g n) = ∑ j ∈ Finset.range k, ∑' m : ℕ, g (k*m+j) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  let e := (Equiv.prodComm (Fin k) ℕ).trans (Nat.divModEquiv k).symm
  have hs : Summable (fun p => g (e p)) := e.summable_iff.mpr h
  rw [← e.tsum_eq g,hs.tsum_prod,tsum_fintype,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => tsum_congr fun m => ?_
  change g (m*k+j.val) = _
  rw [Nat.mul_comm m k]

end Flows.Framework.YoungStructure.Obstruction
