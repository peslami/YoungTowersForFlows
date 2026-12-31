module

public import Flows.Anosov.Equilibrium.GibbsUniqueLocal
public import Flows.Anosov.Sections.SectionEquilibriumReduction

/-! # Uniqueness of the equilibrium measure from the lifted product -/

@[expose] public section
open Set Metric MeasureTheory Real Flows.Framework Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flows.Anosov.Flow LeafDistance Relative Transverse Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ}
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    {F : PlaqueFamily A φ P} {G : PlaqueFamily A.backward φ P}

/-- Lower mass at every radius.
Fix the requested radius before taking a finite subcover by
neighborhoods that carry the lower mass bound. -/
theorem LiftFormula.lowerGibbs (h : LiftFormula μ F G)
    (hf : F.C = {D : LeafDistance A ℝ F.a | D.UnitLine})
    (hg : G.C = {E : LeafDistance A.backward ℝ G.a | E.UnitLine})
    (hm : A.Invariant μ) (hφ : HolderControl φ α K) (ha : α ∈ Ioc (0:ℝ) 1) :
    A.LowerGibbs μ φ P := by
  classical
  let _ := A.compact
  let _ := A.connected
  let _ : IsFiniteMeasure μ := ⟨hm.1.trans_lt ENNReal.one_lt_top⟩
  intro r hr
  have he : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ C > 0,
      ∀ n : ℕ, 0 < n → ∀ x ∈ U, C * exp (A.logCost φ P n x) ≤ μ.real (A.orbitBall n r x) := by
    intro p
    obtain ⟨U,B,D,f,hp,he,hD,hl,hf',h₁,h₂⟩ := h.centered hf hg hm hφ ha p
    exact B.gibbs_lower hp he hφ ha.1 hD hl hf' h₁ h₂ hr
  choose U ho hu C hc hC using he
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hu x⟩)
  obtain ⟨z⟩ := (inferInstance : Nonempty M)
  obtain ⟨u,hu',_⟩ := mem_iUnion₂.mp (hs (mem_univ z))
  obtain ⟨v,_,hv⟩ := Finset.exists_min_image s C ⟨u,hu'⟩
  refine ⟨C v,hc v,?_⟩
  intro n hn x
  obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact (mul_le_mul_of_nonneg_right (hv p hp) (exp_pos _).le).trans (hC p n hn x hx)

/-- Identification of the lifted measure.
The product formula and invariance determine the pressure and give
the unique equilibrium measure. The competing measures are unrestricted
invariant Borel measures of mass one. -/
theorem LiftFormula.unique (h : LiftFormula μ F G)
    (hf : F.C = {D : LeafDistance A ℝ F.a | D.UnitLine})
    (hg : G.C = {E : LeafDistance A.backward ℝ G.a | E.UnitLine})
    (hm : A.Invariant μ) (hφ : HolderControl φ α K) (ha : α ∈ Ioc (0:ℝ) 1) :
    A.Equilibrium φ μ ∧ A.pressure φ = (P : EReal) ∧
      ∀ ν : Measure M, A.Equilibrium φ ν → ν = μ := by
  let _ : IsFiniteMeasure μ := ⟨hm.1.trans_lt ENNReal.one_lt_top⟩
  have hl := h.lowerGibbs hf hg hm hφ ha
  obtain ⟨he,hp⟩ := h.equilibrium hf hg hm hφ ha (hl.pressure_le hm hφ ha.1)
  refine ⟨he,hp,?_⟩
  have hb : ∀ p, Nonempty (ProductChart A μ p) := by
    intro p
    obtain ⟨U,B,D,f,hp',h₀,_⟩ := h.centered hf hg hm hφ ha p
    obtain ⟨B',_⟩ := B.normalize
    exact ⟨B'.product ⟨hp',h₀.symm ▸ mem_ball_self U.pos⟩⟩
  have h' : LocalProducts A μ φ P (fun _ _ _ => True) :=
    (h.plaques hf hg).localProducts hφ ha (fun _ _ _ _ _ => trivial)
  intro ν hn
  let _ : IsFiniteMeasure ν := ⟨hn.2.1.1.trans_lt ENNReal.one_lt_top⟩
  apply hl.unique hm (h'.ergodic hm) hb hn
  rw [← hp]
  exact iSup₂_le he.2.2

end Flows.Anosov.Equilibrium
