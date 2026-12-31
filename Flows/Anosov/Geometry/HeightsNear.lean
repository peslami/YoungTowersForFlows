module

public import Flows.Anosov.Geometry.HeightsStretch

/-! # Local estimates for Riemannian distance -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.Heights
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M N E : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- Short connecting curve.
Join nearby points by a curve that remains inside the chosen neighborhood. -/
theorem short {x y p : M} {r : ℝ} (hx : x ∈ ball p (r/6)) (hy : y ∈ ball p (r/6))
    (hne : x ≠ y) :
    letI := A.metric
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ ContMDiffOn I₁ I₃ 1 γ (Icc 0 1) ∧
      pathELength I₃ γ 0 1 < ENNReal.ofReal (2*dist x y) ∧
      ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ ball p r := by
  let := A.metric
  have hp := dist_pos.mpr hne
  have h : riemannianEDist I₃ x y < ENNReal.ofReal (2*dist x y) := by
    rw [← A.distance.out,edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp.le).mpr (by linarith)
  obtain ⟨γ,hx',hy',hc,hℓ⟩ := exists_lt_of_riemannianEDist_lt h
  refine ⟨γ,hx',hy',hc,hℓ,fun t ht => ?_⟩
  have h₁ : edist x (γ t) < ENNReal.ofReal (2*dist x y) := by
    rw [A.distance.out]
    exact lt_of_le_of_lt (riemannianEDist_le_pathELength
      (hc.mono (Icc_subset_Icc_right ht.2)) hx' rfl ht.1)
      ((pathELength_mono le_rfl ht.2).trans_lt hℓ)
  rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at h₁
  rw [mem_ball] at hx hy ⊢
  linarith only [hp,hx,hy,h₁,dist_triangle x p y,dist_triangle (γ t) x p,
    dist_comm (γ t) x,dist_comm p y]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace N] [ChartedSpace E N]
    [RiemannianBundle (fun y : N => TangentSpace 𝓘(ℝ,E) y)]
    [IsRiemannianManifold 𝓘(ℝ,E) N]
local notation "J" => 𝓘(ℝ, E)

/-- Local Lipschitz estimate.
Apply length comparison along a short connecting curve. -/
theorem near {f : M → N} {p : M} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᶠ y in 𝓝 p, ContMDiffAt I₃ J 1 f y)
    (hn : ∀ᶠ y in 𝓝 p, ∀ v : TangentSpace I₃ y, ‖mfderiv I₃ J f y v‖ ≤ C * A.len y v) :
    ∀ᶠ w : M × M in 𝓝 (p,p), dist (f w.1) (f w.2) ≤ 2*C*dist w.1 w.2 := by
  let := A.metric
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hf.and hn)
  filter_upwards [ball_mem_nhds (p,p) (div_pos hr (by norm_num : (0:ℝ)<6))] with w hw
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hw
  by_cases he : w.1 = w.2
  · simp [he]
  obtain ⟨γ,hx,hy,hg,hℓ,hb⟩ := short A hw.1 hw.2 he
  have he := compare (f := f) A hC hg
    (fun t ht => (h (hb t ht)).1) (fun t ht => (h (hb t ht)).2)
  rw [hx,hy,edist_dist] at he
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2*C*dist w.1 w.2)).mp
  refine he.trans ((mul_le_mul_of_nonneg_left hℓ.le (by positivity)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hC]
  congr 1
  ring

end Flows.Anosov.Flow.Heights
