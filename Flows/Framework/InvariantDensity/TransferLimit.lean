module

public import Flows.Framework.InvariantDensity.TransferMeans

/-! # A regular limit of the transfer means

Take a subsequence for the logarithms and exponentiate. The resulting
function has integral one by the common upper bound.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
open Topology
variable [MeasurableSpace X] {B : BranchData X Y ι} {q : ι → X → ℝ}
    {F : X → X} {A : ι → Set X} {μ : Measure X}
variable [MetricSpace X] {lam ζ C D : ℝ} {f : X → ℝ}
namespace ReferenceLaw
variable [Countable ι]
variable (g : ReferenceLaw B q F A μ) (d : Past.Distortion B q lam ζ C)
include g d

/-- Mass of a pointwise limit. The exponential
bound is integrable against the finite reference measure. -/
theorem limit_mass {φ : ℕ → ℕ}
    (h : ∀ x, Tendsto (fun n => transferMean B q (φ n) x) atTop (𝓝 (f x))) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = 1 := by
  let L := ENNReal.ofReal (Real.exp (distortionBound lam ζ C))
  have ht := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun n x => ENNReal.ofReal (transferMean B q (φ n) x))
    (f := fun x => ENNReal.ofReal (f x)) (fun _ => L)
    (fun n => (g.means d (φ n)).measurable.ennreal_ofReal)
    (fun n => Eventually.of_forall fun x =>
      ENNReal.ofReal_le_ofReal (g.mean_bounds d (φ n) x).2)
    (by rw [lintegral_const,g.mass,mul_one]; exact ENNReal.ofReal_ne_top)
    (Eventually.of_forall fun x => ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h x))
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (g.means d (φ n)).mass.symm))

/-- Regular limit. The same subsequence works
on the entire future space. Its limit is everywhere positive. -/
theorem subsequence [TopologicalSpace.SeparableSpace X] :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : X → ℝ,
      RegularDensity μ f ζ (distortionBound lam ζ C) ∧
      ∀ x, Tendsto (fun n => transferMean B q (φ n) x) atTop (𝓝 (f x)) := by
  obtain ⟨z,_⟩ := nonempty_of_measure_ne_zero (g.mass.trans_ne one_ne_zero)
  let _ : Nonempty X := ⟨z⟩
  let D := distortionBound lam ζ C
  let u := fun n x => Real.log (transferMean B q n x)
  have hb (n : ℕ) (x : X) : u n x ∈ Icc (-D) D := by
    have hp := (g.means d n).pos x
    exact ⟨(Real.le_log_iff_exp_le hp).mpr (g.mean_bounds d n x).1,
      (Real.log_le_iff_le_exp hp).mpr (g.mean_bounds d n x).2⟩
  obtain ⟨φ,hφ,v,hv⟩ := holder_subsequence u d.exponent hb (fun n => (g.means d n).logs)
  let w := fun x => Real.exp (v x)
  have hw (x : X) : Tendsto (fun n => transferMean B q (φ n) x) atTop (𝓝 (w x)) := by
    refine (hv x).rexp.congr' (Eventually.of_forall fun n => ?_)
    exact Real.exp_log ((g.means d (φ n)).pos x)
  refine ⟨φ,hφ,w,⟨⟨fun x => Real.exp_pos _,?_⟩,?_,g.limit_mass d hw⟩,hw⟩
  · intro x y
    simp only [w,Real.log_exp]
    exact le_of_tendsto ((hv x).sub (hv y)).abs
      (Eventually.of_forall fun n => (g.means d (φ n)).logs x y)
  · exact measurable_of_tendsto_metrizable
      (fun n => (g.means d (φ n)).measurable) (tendsto_pi_nhds.mpr hw)

end ReferenceLaw
end Flows.Framework
