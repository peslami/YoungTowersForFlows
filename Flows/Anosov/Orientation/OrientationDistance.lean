module

public import Flows.Anosov.Orientation.OrientationRegular
public import Mathlib.Topology.Connected.HausdorffMeasure

/-! # Distance on the connected cover -/

@[expose] public section
open Set Filter Manifold Bundle MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Orientation.Sheet
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [IsManifold I₃ 1 M]
    [IsManifold I₃ ∞ M] [RiemannianBundle (fun x : M => TangentSpace I₃ x)]
    [IsContMDiffRiemannianBundle I₃ ∞ Space (fun x : M => TangentSpace I₃ x)]
    [CompactSpace M] [ConnectedSpace (Sheet M)]

/-- Induced distance.
Use lengths in the lifted Riemannian structure. -/
@[instance_reducible] def metric : MetricSpace (Sheet M) :=
  letI : IsContinuousRiemannianBundle Space (fun x : Sheet M => TangentSpace I₃ x) :=
    ⟨by
      obtain ⟨g,hg,he⟩ := (regular (M := M)).exists_contMDiff
      exact ⟨g,hg.continuous,he⟩⟩
  letI := EMetricSpace.ofRiemannianMetric I₃ (Sheet M)
  EMetricSpace.toMetricSpace fun x y => isPreconnected_univ.edist_ne_top (mem_univ x) (mem_univ y)

/-- Riemannian distance identity.
Use the definition of the induced metric. -/
theorem distance :
    letI := metric (M := M)
    IsRiemannianManifold I₃ (Sheet M) := by
  let := metric (M := M)
  exact ⟨fun _ _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Nonexpanding projection.
Project each curve and use the equality of speeds. -/
theorem nonexpanding [h : IsRiemannianManifold I₃ M] :
    letI := metric (M := M)
    ∀ x y : Sheet M, dist x.base y.base ≤ dist x y := by
  let := metric (M := M)
  intro x y
  rw [← ENNReal.ofReal_le_ofReal_iff dist_nonneg,← edist_dist,← edist_dist,h.out,
    (distance (M := M)).out]
  by_contra! he
  obtain ⟨γ,hx,hy,hγ,hℓ⟩ := exists_lt_of_riemannianEDist_lt he
  have hu := riemannianEDist_le_pathELength
    (regular_base.comp_contMDiffOn hγ) (congrArg base hx) (congrArg base hy) zero_le_one
  apply (not_lt_of_ge hu)
  refine lt_of_eq_of_lt ?_ hℓ
  rw [pathELength_eq_lintegral_mfderiv_Ioo,pathELength_eq_lintegral_mfderiv_Ioo]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hd := (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  dsimp only
  rw [mfderiv_comp_apply t ((regular_base (n := 1)).mdifferentiable one_ne_zero (γ t)) hd,
    derivative]

end Flows.Anosov.Orientation.Sheet
