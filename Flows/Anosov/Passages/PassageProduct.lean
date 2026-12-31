module

public import Flows.Anosov.Passages.PassageDeterminant
public import Flows.Anosov.Passages.PassageLabels

/-! # Local product form of the projected time map -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b c : Chart M} {T : ℝ} {z : Coordinates}

/-- First scalar function.
Hold the second label and height at their reference values. -/
def firstMap (A : Flow M) (b c : Chart M) (T : ℝ) (z : Coordinates) (x : ℝ) :=
  (flight A b c T ((x,z.1.2),z.2)).1.1

/-- Second scalar function.
Hold the first label and height at their reference values. -/
def secondMap (A : Flow M) (b c : Chart M) (T : ℝ) (z : Coordinates) (y : ℝ) :=
  (flight A b c T ((z.1.1,y),z.2)).1.2

/-- Local product representation.
Apply the separate label identities in a small coordinate ball. -/
theorem product (hb : A.Adapted b) (hc : A.Adapted c) (hz : z ∈ domain A b c T) :
    DifferentiableAt ℝ (firstMap A b c T z) z.1.1 ∧
    DifferentiableAt ℝ (secondMap A b c T z) z.1.2 ∧
    ∀ᶠ w in 𝓝 z, (flight A b c T w).1 =
      (firstMap A b c T z w.1.1,secondMap A b c T z w.1.2) := by
  have hf := flight_diff hb hc hz
  refine ⟨?_,?_,?_⟩
  · have hg : DifferentiableAt ℝ (fun x : ℝ => ((x,z.1.2),z.2)) z.1.1 := by fun_prop
    have ht := hf.comp z.1.1 hg
    exact ht.fst.fst
  · have hg : DifferentiableAt ℝ (fun y : ℝ => ((z.1.1,y),z.2)) z.1.2 := by fun_prop
    have ht := hf.comp z.1.2 hg
    exact ht.fst.snd
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (open_domain A b c T) _ hz
  filter_upwards [ball_mem_nhds z hr] with w hw
  have he {v : Coordinates} (hv : v ∈ ball z r) := labels hb hc (convex_ball _ _) hs hw hv
  have hw' := mem_ball.mp hw
  rw [Prod.dist_eq,Prod.dist_eq] at hw'
  obtain ⟨hx,hy⟩ := max_lt_iff.mp (max_lt_iff.mp hw').1
  have hu : ((w.1.1,z.1.2),z.2) ∈ ball z r := by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq,dist_self,dist_self]
    exact max_lt (max_lt hx hr) hr
  have hv : ((z.1.1,w.1.2),z.2) ∈ ball z r := by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq,dist_self,dist_self]
    exact max_lt (max_lt hr hy) hr
  exact Prod.ext ((he hu).1 rfl) ((he hv).2 rfl)

end Flows.Anosov.Passage
