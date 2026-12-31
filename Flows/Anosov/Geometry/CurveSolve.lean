module

public import Flows.Anosov.Geometry.CurveJoint
public import Flows.Anosov.Geometry.CurveInverse

/-! # Local integral curves with Hölder derivatives -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Charts.LocalFlow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : ℝ} {f : E → E} {g : E → ℝ → E} {x : E}

/-- Local family of integral curves.
Require the initial value and differential equation near the initial point and time. -/
def IntegralCurves (f : E → E) (g : E → ℝ → E) (x : E) : Prop :=
  ContinuousAt (Function.uncurry g) (x,0) ∧
    ∀ᶠ z : E × ℝ in 𝓝 (x,0), g z.1 0 = z.1 ∧
      HasDerivAt (g z.1) (f (g z.1 z.2)) z.2

/-- Common domain of estimates.
Shrink the neighborhood and time interval to satisfy the field bounds. -/
theorem IntegralCurves.tube (hg : IntegralCurves f g x)
    (hf : HolderDerivative η f x) (he : 0 < η) :
    ∃ U V T K, x ∈ U ∧ Tube f g U V T K η := by
  obtain ⟨C,hC,hc⟩ := hf.2
  obtain ⟨V,hV,W,hW,hd⟩ := mem_nhds_prod_iff.mp hc
  obtain ⟨D,hD,hd'⟩ := hf.local_bound
  let K := max C (max D (‖f x‖+1))
  have hK : 0 < K := lt_of_lt_of_le (by positivity : 0 < ‖f x‖+1)
    ((le_max_right _ _).trans (le_max_right _ _))
  have h₁ : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 1 f z ∧ ‖f z‖ ≤ K ∧ ‖fderiv ℝ f z‖ ≤ K := by
    filter_upwards [hf.1.eventually (by simp),hd',hf.1.continuousAt.norm.eventually
      (ge_mem_nhds (show ‖f x‖ < ‖f x‖+1 by linarith))] with z hz hz' hm
    exact ⟨hz,hm.trans ((le_max_right _ _).trans (le_max_right _ _)),
      hz'.2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (inter_mem hW h₁))
  have hu : ∀ᶠ z : E × ℝ in 𝓝 (x,0), g z.1 z.2 ∈ ball x r := by
    have h₀ : Function.uncurry g (x,0) = x := hg.2.self_of_nhds.1
    exact hg.1.eventually (h₀.symm ▸ ball_mem_nhds x hr)
  obtain ⟨Y,Z,hY,hy,hZ,hz,hsub⟩ := mem_nhds_prod_iff'.mp (inter_mem hu hg.2)
  obtain ⟨d,hd₀,hz'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hZ.mem_nhds hz)
  let T := min d (1/2/K)
  have hT : 0 < T := by unfold T; positivity
  have hT' : K*T ≤ 1/2 := by rw [mul_comm]; exact (le_div_iff₀ hK).mp (min_le_right _ _)
  have h₂ {t : ℝ} (ht : t ∈ Icc (-T) T) : t ∈ Z := by
    apply hz'
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
    exact (abs_le.mpr ht).trans (min_le_left _ _)
  refine ⟨Y,ball x r,T,K,hy,hY,convex_ball _ _,hT,hK.le,hT',he,
    fun _ hy => (hs hy).2.2.1,fun _ hy => (hs hy).2.2.2.1,
    fun _ hy => (hs hy).2.2.2.2,?_,?_,?_,?_⟩
  · intro u hu v hv
    have h₃ := hd (show (u,v) ∈ V ×ˢ W from ⟨(hs hu).1,(hs hv).2.1⟩)
    change ‖fderiv ℝ f u-fderiv ℝ f v‖ ≤ C * ‖u-v‖^η at h₃
    exact h₃.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact fun y hy => (hsub (show (y,(0:ℝ)) ∈ Y ×ˢ Z from ⟨hy,hz⟩)).2.1
  · exact fun y hy t ht => (hsub (show (y,t) ∈ Y ×ˢ Z from ⟨hy,h₂ ht⟩)).1
  · exact fun y hy t ht =>
      (hsub (show (y,t) ∈ Y ×ˢ Z from ⟨hy,h₂ ht⟩)).2.2.hasDerivWithinAt

variable [CompleteSpace E]

/-- Regularity of a given family.
Apply the joint derivative estimate on the smaller common domain. -/
theorem IntegralCurves.regular (hg : IntegralCurves f g x)
    (hf : HolderDerivative η f x) (he : 0 < η) (he' : η ≤ 1) :
    HolderDerivative η (Function.uncurry g) (x,0) := by
  obtain ⟨U,V,T,K,hx,h⟩ := hg.tube hf he
  obtain ⟨C,hC,h'⟩ := h.regularity he'
  exact HolderDerivative.of_open he hC (h.openU.prod isOpen_Ioo)
    ⟨hx,neg_neg_of_pos h.time,h.time⟩ h'

/-- Local existence of integral curves.
Choose a common interval for nearby initial values by Picard iteration. -/
theorem integral_curves (hf : ContDiffAt ℝ 1 f x) :
    ∃ g : E → ℝ → E, IntegralCurves f g x := by
  obtain ⟨ε,hε,a,r,L,K,hr,h⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨α,ha,hc⟩ := (h 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hr' : 0 < (r:ℝ) := hr
  have ht : (0:ℝ) ∈ Ioo (0-ε) (0+ε) := ⟨by linarith,by linarith⟩
  refine ⟨Function.curry α, hc.continuousAt
    (prod_mem_nhds (closedBall_mem_nhds _ hr') (Icc_mem_nhds ht.1 ht.2)),?_⟩
  filter_upwards [prod_mem_nhds (closedBall_mem_nhds x hr') (isOpen_Ioo.mem_nhds ht)] with z hz
  exact ⟨(ha _ hz.1).1,((ha _ hz.1).2 _ (Ioo_subset_Icc_self hz.2)).hasDerivAt
    (Icc_mem_nhds hz.2.1 hz.2.2)⟩

/-- Regularity of integral curves.
The family retains the Hölder exponent of the derivative of the vector field. -/
theorem solve (hf : HolderDerivative η f x) (he : 0 < η) (he' : η ≤ 1) :
    ∃ g : E → ℝ → E, IntegralCurves f g x ∧ HolderDerivative η (Function.uncurry g) (x,0) := by
  obtain ⟨g,hg⟩ := integral_curves hf.1
  exact ⟨g,hg,hg.regular hf he he'⟩

end Flows.Anosov.Charts.LocalFlow
