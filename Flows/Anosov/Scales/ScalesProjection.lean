module

public import Flows.Anosov.Scales.ScalesFlightSides
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Fixed-time projection between two nearby disks.
The time in this step can be nonintegral. -/
@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U W : Box A} {T r x y : ℝ} {p : ℝ × ℝ}

/-- Projection from a coordinate neighborhood.
Use the same real time throughout the neighborhood. The reference
point has zero height in the first box. -/
def Projects (U W : Box A) (T : ℝ) (p : ℝ × ℝ) (r : ℝ) :=
  ball ((p,(0:ℝ)):Coordinates) r ⊆ domain A U.b W.b T

/-- Separate coordinates on the entire neighborhood. -/
theorem Projects.read (h : Projects U W T p r) {z : Coordinates} (hz : z ∈ ball (p,0) r) :
    (flight A U.b W.b T z).1 =
      (firstMap A U.b W.b T (p,0) z.1.1,secondMap A U.b W.b T (p,0) z.1.2) := by
  have he {v : Coordinates} (hv : v ∈ ball (p,0) r) :=
    Passage.labels U.adapted W.adapted (convex_ball _ _) h hz hv
  have hr := dist_nonneg.trans_lt (mem_ball.mp hz)
  simp only [mem_ball,Prod.dist_eq,max_lt_iff] at hz
  have hu : ((z.1.1,p.2),(0:ℝ)) ∈ ball (p,0) r := by
    simp only [mem_ball,Prod.dist_eq,max_lt_iff,dist_self]
    exact ⟨⟨hz.1.1,hr⟩,hr⟩
  have hv : ((p.1,z.1.2),(0:ℝ)) ∈ ball (p,0) r := by
    simp only [mem_ball,Prod.dist_eq,max_lt_iff,dist_self]
    exact ⟨⟨hr,hz.1.2⟩,hr⟩
  exact Prod.ext ((he hu).1 rfl) ((he hv).2 rfl)

/-- Continuous derivative for the full flight. -/
theorem flight_regular {w : Coordinates} (hw : w ∈ domain A U.b W.b T) :
    ContDiffAt ℝ 1 (flight A U.b W.b T) w := by
  have hq : A.act T (U.b.symm w) ∈ W.b.source := hw.2
  have hg := W.adapted.2.1.contMDiffAt (W.b.open_source.mem_nhds hq)
  have hf := U.adapted.2.2.1.contMDiffAt (U.b.open_target.mem_nhds hw.1)
  exact contMDiffAt_iff_contDiffAt.mp ((hg.comp _
    ((A.spatial T _).of_le (by decide))).comp _ hf)

/-- Regularity of the two label changes. -/
theorem Projects.regular (h : Projects U W T p r) (hx : x ∈ ball p.1 r) (hy : y ∈ ball p.2 r) :
    ContDiffAt ℝ 1 (firstMap A U.b W.b T (p,0)) x ∧
    ContDiffAt ℝ 1 (secondMap A U.b W.b T (p,0)) y := by
  have hr := dist_nonneg.trans_lt (mem_ball.mp hx)
  have hu : ((x,p.2),(0:ℝ)) ∈ ball (p,0) r := by
    simp only [mem_ball,Prod.dist_eq,max_lt_iff,dist_self]
    exact ⟨⟨hx,hr⟩,hr⟩
  have hv : ((p.1,y),(0:ℝ)) ∈ ball (p,0) r := by
    simp only [mem_ball,Prod.dist_eq,max_lt_iff,dist_self]
    exact ⟨⟨hr,hy⟩,hr⟩
  have hf : ContDiffAt ℝ 1 (fun a : ℝ => ((a,p.2),(0:ℝ))) x := by fun_prop
  have hg : ContDiffAt ℝ 1 (fun a : ℝ => ((p.1,a),(0:ℝ))) y := by fun_prop
  have h₁ := flight_regular (U := U) (W := W) (h hu)
  have h₂ := flight_regular (U := U) (W := W) (h hv)
  have h₃ : ContDiffAt ℝ 1 (flight A U.b W.b T ∘ (fun a : ℝ => ((a,p.2),(0:ℝ)))) x :=
    ContDiffAt.comp x h₁ hf
  have h₄ : ContDiffAt ℝ 1 (flight A U.b W.b T ∘ (fun a : ℝ => ((p.1,a),(0:ℝ)))) y :=
    ContDiffAt.comp y h₂ hg
  exact ⟨h₃.fst.fst,h₄.fst.snd⟩

/-- Membership in the full neighborhood at zero height. -/
theorem at_zero {p : ℝ × ℝ} (hx : x ∈ ball p.1 r) (hy : y ∈ ball p.2 r) :
    ((x,y),(0:ℝ)) ∈ ball (p,0) r := by
  simp only [mem_ball,Prod.dist_eq,max_lt_iff,dist_self]
  exact ⟨⟨hx,hy⟩,dist_nonneg.trans_lt (mem_ball.mp hx)⟩

/-- Both disks on the projected product.
For each pair of image labels select the two preimages separately. -/
theorem Projects.forms (h : Projects U W T p r) :
    (A.coefficients U.b).ContinuousCoefficients (ball p.1 r) (ball p.2 r) ∧
    (A.coefficients W.b).ContinuousCoefficients
      (firstMap A U.b W.b T (p,0) '' ball p.1 r)
      (secondMap A U.b W.b T (p,0) '' ball p.2 r) := by
  refine ⟨U.adapted.continuous_coefficients (fun z hz => (h (at_zero hz.1 hz.2)).1),
    W.adapted.continuous_coefficients ?_⟩
  rintro ⟨_,_⟩ ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩
  have ht := at_zero (p := p) ha hb
  have hu : flight A U.b W.b T ((a,b),0) ∈ W.b.target := W.b.map_source (h ht).2
  have hh := W.adapted.base (u := (flight A U.b W.b T ((a,b),0)).1)
    (t := (flight A U.b W.b T ((a,b),0)).2) hu
  rwa [h.read ht] at hh

end Flows.Anosov.Scales
