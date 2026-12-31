module

public import Flows.Anosov.Equilibrium.GibbsEntropyUpper
public import Flows.Anosov.Records.RecordsSmallAtlas

/-! # Equilibrium of an invariant measure given by the lifted product -/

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

/-- The central arc of a prescribed box.
Retain the arclength coordinate and the original first projection. -/
theorem LiftFormula.centered (h : LiftFormula μ F G)
    (hf : F.C = {D : LeafDistance A ℝ F.a | D.UnitLine})
    (hg : G.C = {E : LeafDistance A.backward ℝ G.a | E.UnitLine})
    (hm : A.Invariant μ) (hφ : HolderControl φ α K) (ha : α ∈ Ioc (0:ℝ) 1) :
    ∀ z : M, ∃ (U : Passage.Box A) (B : PlaqueProduct μ U)
      (D : LeafDistance A ℝ F.a) (f : ℝ → ℝ),
      z ∈ U.b.source ∧ U.b z = 0 ∧ D ∈ F.C ∧ D.UnitLine ∧ ContinuousOn f (labels U) ∧
      (∀ u ∈ labels U, D.point (f u) = (outer_origin U).oU u 0) ∧
      B.first = projected f (labels U) (D.leafMeasure F.ha φ P F.r) := by
  let _ : IsFiniteMeasure μ := ⟨hm.1.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨c,hc,H⟩ := h
  intro z
  obtain ⟨V,hz,he⟩ := Passage.Box.around A z
  have h₀ : (0:Coordinates) ∈ V.b.target := he ▸ V.b.map_source hz.1
  obtain ⟨d,hd,k⟩ := H V.b V.adapted h₀
  obtain ⟨r,hr,g⟩ := restrict_product V.adapted h₀
  have hh : |(V.b z).2| < min d r := by simpa [he] using lt_min hd hr
  obtain ⟨U,hu,hs⟩ := Passage.box_near (Q := fun b x => b = V.b ∧ |(b x).2| < min d r)
    V.adapted hz.1 he ((Eventually.of_forall fun _ => rfl).and
      ((V.b.continuousAt hz.1).snd.abs.eventually (gt_mem_nhds hh)))
  have hb : U.b = V.b := (hs z (U.inner_outer (U.core_inner hu))).1
  have hw := Records.outer_height U (fun x hx => (hs x hx).2)
  obtain ⟨D,E,f,q,hD,hE,hl,hq,h₁,h₂,hs'⟩ := k U hb (lt_min_iff.mp hw).1
  let ν := projected f (labels U) (D.leafMeasure F.ha φ P F.r)
  let σ := projected q (labels U) (E.leafMeasure G.ha φ P G.r)
  have hD' : D ∈ F.C := by rw [hf]; exact hD
  have hE' : E ∈ G.C := by rw [hg]; exact hE
  obtain ⟨l,L,hl'⟩ := hD.first_chart hl h₁
  obtain ⟨j,J,hq'⟩ := second_chart hE hq h₂
  have hx : F.projects (labels U) (fun x => (outer_origin U).oU x 0) ν :=
    ⟨D,hD',f,l,L,hl',h₁,rfl⟩
  have hy : G.projects (labels U) (fun y => (outer_origin U).oU 0 y) σ :=
    ⟨E,hE',q,j,J,hq',h₂,rfl⟩
  obtain ⟨hν,hi,_⟩ := PlaqueFamily.bounds hx hφ ha.1
  obtain ⟨hσ,hj,_⟩ := PlaqueFamily.bounds hy hφ ha.1
  obtain ⟨m,hm',hi'⟩ := in_box U.adapted hm.2
  obtain ⟨β,a,C,R,hp,ht⟩ :=
    g U hb (lt_min_iff.mp hw).2 μ m ν σ φ P c α K hi' hs' hc hφ ha
  let B : PlaqueProduct μ U :=
    ⟨m,ν,σ,hm',hν,hσ,hi',hi,hj,φ,α,K,P,c,β,a,C,4,R,_,_,_,_,hφ,ha,hc,hp,ht⟩
  exact ⟨U,B,D,f,hu.1,by rw [hb,he],hD',hD,hl,h₁,rfl⟩

/-- Local mass bound for the lifted product.
Choose the chart at the given center and then choose its radius.
Read the first coordinate measure on the original strong unstable
arc before normalizing the transverse marginals. -/
theorem LiftFormula.localGibbs (h : LiftFormula μ F G)
    (hf : F.C = {D : LeafDistance A ℝ F.a | D.UnitLine})
    (hg : G.C = {E : LeafDistance A.backward ℝ G.a | E.UnitLine})
    (hm : A.Invariant μ) (hφ : HolderControl φ α K) (ha : α ∈ Ioc (0:ℝ) 1) :
    A.LocalGibbs μ φ P := by
  intro z
  obtain ⟨U,B,D,f,hz,he,hD',hD,hl,h₁,hm'⟩ := h.centered hf hg hm hφ ha z
  exact B.gibbs hz he hφ ha.1 hD' hD hl h₁ hm'

/-- Equilibrium from the lifted product.
The pressure in the leaf weights is required to dominate the
variational pressure of the flow. The mass estimate then gives
attainment of this pressure. -/
theorem LiftFormula.equilibrium (h : LiftFormula μ F G)
    (hf : F.C = {D : LeafDistance A ℝ F.a | D.UnitLine})
    (hg : G.C = {E : LeafDistance A.backward ℝ G.a | E.UnitLine})
    (hm : A.Invariant μ) (hφ : HolderControl φ α K) (ha : α ∈ Ioc (0:ℝ) 1)
    (hp : A.pressure φ ≤ (P : EReal)) :
    A.Equilibrium φ μ ∧ A.pressure φ = (P : EReal) := by
  have h' := h.localGibbs hf hg hm hφ ha
  obtain ⟨q,C,hC,hq⟩ := h'.partition
  exact ⟨hq.equilibrium hC hm hφ ha hp,
    le_antisymm hp ((hq.le_energy hC hm hφ ha.1).trans (le_iSup₂_of_le μ hm le_rfl))⟩

end Flows.Anosov.Equilibrium
