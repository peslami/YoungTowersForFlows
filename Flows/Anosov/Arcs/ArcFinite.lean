module

public import Flows.Anosov.Arcs.ArcCover

/-! # Finite measured covers with arbitrary inner intervals -/

@[expose] public section
open Set MeasureTheory Flows.Framework
noncomputable section
namespace Flows.Anosov.Arcs
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M] [BorelSpace M]
    {A : Flow M} {μ : Measure M}

/-- Measured covering by strong boxes. -/
def Covers (A : Flow M) (μ : Measure M) (s : Finset (Box A.borelFlow)) : Prop :=
  (∀ b ∈ s, (∃ D : Rectangle A μ, D.Realizes b) ∧ InChart A μ b) ∧
    ∀ p, ∃ b ∈ s, p ∈ interior (place b '' parameters b)

/-- A finite measured cover. -/
theorem finite_cover (h : Disks A μ) : ∃ s, Covers A μ s := by
  classical
  let := A.compact
  choose b hb hi hc using at_center h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p => interior (place (b p) '' parameters (b p))) (fun _ => isOpen_interior)
    (fun p _ => mem_iUnion.mpr ⟨p,hc p⟩)
  refine ⟨s.image b,?_,?_⟩
  · intro q hq
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨hb p,hi p⟩
  intro p
  obtain ⟨q,hq,hp'⟩ := mem_iUnion₂.mp (hs (mem_univ p))
  exact ⟨b q,Finset.mem_image_of_mem b hq,hp'⟩

/-- Compact inner intervals. -/
def Inner {P : BorelFlow M} (b : Box P) :=
  {S : Set ℝ // IsCompact S ∧ OrdConnected S ∧ S ⊆ interior b.I}

/-- Changing the allowed support.
The geometry and density remain fixed. -/
def withInner {P : BorelFlow M} (b : Box P) (S : Inner b) : Box P :=
  { b with inner := S.val, innerCompact := S.property.1, inside := S.property.2.2 }

/-- The chart identity is independent of the support. -/
theorem InChart.change {b : Box A.borelFlow} (h : InChart A μ b) (S : Inner b) :
    InChart A μ (withInner b S) := by
  obtain ⟨h₁,h₂⟩ := h
  exact ⟨h₁,h₂⟩

/-- Uniform equidistribution on both measured covers.
Choose both finite covers before the inner intervals. Fixing these intervals
and the two exponents gives a common multiplicative constant and decay rate. -/
theorem measured_arcs (hf : Disks A μ) (hr : Disks A.backward μ)
    (hμ : μ univ = 1) (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (hm : Scales.Rates A μ) :
    ∃ (s : Finset (Box A.borelFlow)) (t : Finset (Box A.backward.borelFlow)),
      Covers A μ s ∧ Covers A.backward μ t ∧
      ∀ (I : ∀ i : s, Inner i.val) (J : ∀ j : t, Inner j.val),
      ∀ γ α : ℝ, γ ∈ Ioc (0 : ℝ) 1 → α ∈ Ioc (0 : ℝ) 1 →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        (∀ i : s, AtRate A.borelFlow μ (withInner i.val (I i)).toFamily γ α C c) ∧
        ∀ j : t, AtRate A.backward.borelFlow μ (withInner j.val (J j)).toFamily γ α C c := by
  obtain ⟨s,hs⟩ := finite_cover hf
  obtain ⟨t,ht⟩ := finite_cover hr
  refine ⟨s,t,hs,ht,fun I J _ _ => ?_⟩
  exact both_atlases (fun i : s => withInner i.val (I i)) (fun j : t => withInner j.val (J j))
    (fun i => (hs.1 _ i.property).2.change _) (fun j => (ht.1 _ j.property).2.change _) hμ hp hm

end Flows.Anosov.Arcs
