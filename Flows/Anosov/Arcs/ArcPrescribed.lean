module

public import Flows.Anosov.Arcs.ArcMeasuredBox

/-! # Individual arcs in prescribed measured rectangles -/

@[expose] public section
open Set MeasureTheory Flows.Framework
noncomputable section
namespace Flows.Anosov.Arcs
open Flow Visits Transverse Records Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M] [BorelSpace M]
    {A : Flow M} {μ : Measure M}

/-- A prescribed rectangle and its inner interval.
The two strong origins use the given chart. No return partition enters the data. -/
structure Rectangle (A : Flow M) (μ : Measure M) where
  U : Passage.Box A
  B : MeasuredBox μ U
  regular : ∃ α > 0, Weight (labels U ×ˢ labels U) α B.H
  Q : PlaqueDomain U
  first : (interior Q.origins.I).Nonempty
  second : (interior Q.origins.J).Nonempty
  accessible : ∀ x ∈ Q.origins.I, ∀ y ∈ Q.origins.J, Q.origins.accessible x y
  inner : Set ℝ
  compact : IsCompact inner
  inside : inner ⊆ interior Q.origins.I

/-- Identification of the coordinates and measures.
The transverse measure retains its original mass. Each projected measure has mass one. -/
def Rectangle.Realizes (D : Rectangle A μ) (b : Box A.borelFlow) : Prop :=
  let R := D.Q.origins
  b.I = R.I ∧ b.J = R.J ∧ b.inner = D.inner ∧ b.arc = R.oU ∧
    b.ν = firstMarginal D.B.m R.I R.J R.I ∧ b.σ = secondMarginal D.B.m R.I R.J R.J ∧
    EqOn b.D (Function.uncurry R.D) (R.I ×ˢ R.J) ∧ ArcProduct D.B.m R.I R.J b.H

/-- Construction from the prescribed rectangle. -/
theorem Rectangle.realize (D : Rectangle A μ) :
    ∃ b : Box A.borelFlow, D.Realizes b ∧ InChart A μ b := by
  obtain ⟨α,ha,hw⟩ := D.regular
  obtain ⟨h,hh,ht⟩ := origin_slab D.Q D.accessible
  obtain ⟨b,hi,hj,he,_,ho,hν,hσ,hd,hp,hb⟩ :=
    measured_box D.B hw ha D.Q D.first D.second D.compact D.inside hh ht
  exact ⟨b,⟨hi,hj,he,ho,hν,hσ,hd,hp⟩,hb⟩

/-- For Corollary 16.4. Individual arcs of the prescribed atlases.
Choose the measured boxes before both Hölder exponents and the common rates.
The second family consists of stable arcs traversed in negative time. -/
theorem prescribed_arcs {ι κ : Type*} [Finite ι] [Finite κ]
    (D : ι → Rectangle A μ) (E : κ → Rectangle A.backward μ)
    (hμ : μ univ = 1) (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (hm : Scales.Rates A μ) :
    ∃ (b : ι → Box A.borelFlow) (w : κ → Box A.backward.borelFlow),
      (∀ i, (D i).Realizes (b i)) ∧ (∀ j, (E j).Realizes (w j)) ∧
      ∀ γ α : ℝ, γ ∈ Ioc (0 : ℝ) 1 → α ∈ Ioc (0 : ℝ) 1 →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        (∀ i, AtRate A.borelFlow μ (b i).toFamily γ α C c) ∧
        ∀ j, AtRate A.backward.borelFlow μ (w j).toFamily γ α C c := by
  choose b hb hb' using fun i => (D i).realize
  choose w hw hw' using fun j => (E j).realize
  exact ⟨b,w,hb,hw,fun _ _ => both_atlases b w hb' hw' hμ hp hm⟩

end Flows.Anosov.Arcs
