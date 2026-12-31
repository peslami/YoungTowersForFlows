module

public import Flows.Anosov.Characterization.PeriodicDense
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Baire.Lemmas

/-! # The full manifold as a transitive hyperbolic set -/

@[expose] public section
open Set MeasureTheory Manifold
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- For Theorem B. Surjectivity. Each real time map covers the entire manifold. -/
theorem image (A : Flow M) (t : ℝ) : A.act t '' univ = univ := by
  refine eq_univ_of_forall fun x => ⟨A.act (-t) x,mem_univ _,?_⟩
  rw [A.add,add_neg_cancel,A.zero]

/-- For Theorem B. Absence of fixed points. A stationary orbit contradicts the nonzero generator. -/
theorem nonsingular (A : Flow M) (x : M) : ¬ ∀ t, A.act t x = x := by
  intro hx
  have h := A.trajectories x
  rw [show (fun t => A.act t x) = fun _ => x from funext hx] at h
  have he := (h 0).mfderiv
  rw [mfderiv_const] at he
  have hh := congrArg (fun f => f (1:ℝ)) he
  apply A.nonzero x
  change 0 = (1:ℝ) • A.X x at hh
  simpa using hh.symm

/-- For Theorem B. Dense orbit. The forward open set condition yields a dense orbit,
as in Bowen and Ruelle (1975), p. 183. -/
theorem dense_orbit (ht : A.Transitive) : ∃ x, DenseRange (fun t : ℝ => A.act t x) := by
  let := A.compact
  let := A.connected
  obtain ⟨B,hB,he,hb⟩ := TopologicalSpace.exists_countable_basis M
  let := hB.to_subtype
  let U := fun b : B => ⋃ t : ℝ, A.act t ⁻¹' b.val
  have ho (b : B) : IsOpen (U b) :=
    isOpen_iUnion fun t => (hb.isOpen b.property).preimage (A.spatial t).continuous
  have hd (b : B) : Dense (U b) := by
    refine dense_iff_inter_open.mpr fun V hv hv' => ?_
    have hn : b.val.Nonempty := nonempty_iff_ne_empty.mpr fun h => he (h ▸ b.property)
    obtain ⟨t,_,x,hx,hx'⟩ := ht V _ hv hv' (hb.isOpen b.property) hn
    exact ⟨x,hx,mem_iUnion.mpr ⟨t,hx'⟩⟩
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  refine ⟨x,dense_iff_inter_open.mpr fun V hV hV' => ?_⟩
  obtain ⟨y,hy⟩ := hV'
  obtain ⟨b,hb',_,hsub⟩ := hb.exists_subset_of_mem_open hy hV
  obtain ⟨t,ht⟩ := mem_iUnion.mp (mem_iInter.mp hx ⟨b,hb'⟩)
  exact ⟨A.act t x,hsub ht,t,rfl⟩

/-- For Theorem B. The full hyperbolic set.
Verify the basic set and trapping neighborhood conditions of
Bowen and Ruelle (1975), p. 181, for the whole manifold. -/
theorem full_basic (ht : A.Transitive) :
    (∀ t, A.act t '' univ = univ) ∧ (∀ x, ¬ ∀ t, A.act t x = x) ∧
    Dense A.periodicPoints ∧ (∃ x, DenseRange (fun t : ℝ => A.act t x)) ∧
    ∃ U : Set M, IsOpen U ∧ univ ⊆ U ∧ (⋂ t, A.act t '' U) = univ ∧
      ∀ t ≥ (0:ℝ), A.act t '' U ⊆ U := by
  refine ⟨A.image,A.nonsingular,periodic_dense ht,dense_orbit ht,univ,
    isOpen_univ,Subset.rfl,?_,fun _ _ => subset_univ _⟩
  simp [A.image]

end Flows.Anosov.Flow
