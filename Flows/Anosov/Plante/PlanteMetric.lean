module

public import Flows.Anosov.Plante.PlanteCircuit
public import Flows.Anosov.Plante.CircuitCriterion

/-! # Riemannian distance estimates for strong sides -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.Plante
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ : ℝ → M} {L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}
    {s t K c : ℝ} {b : Chart M} {x : Coordinates}

/-- Distance from speed.
Bound the length of the curve by integrating its speed on the open parameter interval. -/
theorem speed (A : Flow M) (hg : ContMDiffOn I₁ I₃ 1 γ (Icc 0 1))
    (hK : 0 ≤ K) (hv : ∀ t ∈ Ioo (0:ℝ) 1, A.len (γ t) (mfderiv I₁ I₃ γ t 1) ≤ K) :
    dist (γ 0) (γ 1) ≤ K := by
  let := A.metric
  have h : edist (γ 0) (γ 1) ≤ pathELength I₃ γ 0 1 := by
    rw [A.distance.out]
    exact riemannianEDist_le_pathELength hg rfl rfl zero_le_one
  rw [edist_dist,pathELength_eq_lintegral_mfderiv_Ioo] at h
  apply (ENNReal.ofReal_le_ofReal_iff hK).mp
  refine h.trans ?_
  have hh : (∫⁻ _ in Ioo (0:ℝ) 1, ENNReal.ofReal K) = ENNReal.ofReal K := by
    rw [setLIntegral_const,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one]
  refine le_trans ?_ hh.le
  apply setLIntegral_mono measurable_const
  intro t ht
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hv t ht)

/-- Tangent contraction at a signed time.
Use the same estimate for every vector of the given field. -/
def Contracts (A : Flow M) (L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x))
    (s K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ p, ∀ v ∈ L p, A.len (A.act s p) (A.push s p v) ≤ K * A.len p v

/-- Contraction of endpoint distances.
Transport a unit speed bound by the differential of the flow. -/
theorem Contracts.bound (h : Contracts A L s K) (hg : ContMDiffOn I₁ I₃ 1 γ (Icc 0 1))
    (hv : ∀ t ∈ Ioo (0:ℝ) 1, mfderiv I₁ I₃ γ t 1 ∈ L (γ t) ∧
      A.len (γ t) (mfderiv I₁ I₃ γ t 1) ≤ 1) :
    dist (A.act s (γ 0)) (A.act s (γ 1)) ≤ K := by
  refine speed (γ := A.act s ∘ γ) A (((A.spatial s).of_le (by decide)).comp_contMDiffOn hg) h.1 ?_
  intro t ht
  have hd := (hg.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp_apply t ((A.spatial s).mdifferentiable (by decide) (γ t)) hd]
  exact (h.2 _ _ (hv t ht).1).trans (mul_le_of_le_one_right h.1 (hv t ht).2)

/-- Contraction rates for the two directions.
Reverse time on the unstable line. -/
theorem rates (A : Flow M) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      Contracts A A.stable t (K*exp (-c*t)) ∧ Contracts A A.unstable (-t) (K*exp (-c*t)) := by
  obtain ⟨K,c,hK,hc,h⟩ := A.hyperbolic
  exact ⟨K,c,hK,hc,fun t ht =>
    ⟨⟨by positivity,fun p => (h t ht p).1⟩,⟨by positivity,fun p => (h t ht p).2⟩⟩⟩

/-- Small velocities in a chart.
Control Riemannian length near the zero vector of the coordinate tangent bundle. -/
theorem chart_speed (hb : A.Adapted b) (hx : x ∈ b.target) :
    ∀ᶠ y : Coordinates × Coordinates in 𝓝 (x,0),
      A.len (b.symm y.1) (mfderiv Iᶜ I₃ b.symm y.1 y.2) ≤ 1 := by
  let := A.smooth
  let := A.metric
  let F := fun y : Coordinates × Coordinates =>
    A.len (b.symm y.1) (mfderiv Iᶜ I₃ b.symm y.1 y.2)
  have hg : ContinuousAt F (x,0) := by
    apply A.len_continuous
    let f : Coordinates × Coordinates → TangentBundle Iᶜ Coordinates :=
      (tangentBundleModelSpaceHomeomorph Iᶜ).symm
    have hf : Continuous f := (tangentBundleModelSpaceHomeomorph Iᶜ).symm.continuous
    have ht : ContinuousAt (tangentMap Iᶜ I₃ b.symm) (f (x,0)) :=
      (hb.2.2.1.contMDiffAt (b.open_target.mem_nhds hx)).continuousAt_tangentMap (by decide)
    exact ht.comp hf.continuousAt
  have hh : F (x,0) < 1 := by
    have h₀ : mfderiv Iᶜ I₃ b.symm x (0:Coordinates) = 0 := map_zero _
    simp [F,len,h₀]
  exact hg.eventually (ge_mem_nhds hh)

end Flows.Anosov.Flow.Plante
