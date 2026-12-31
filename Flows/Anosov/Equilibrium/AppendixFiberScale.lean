module

public import Flows.Anosov.Geometry.HeightsNear
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # A tangent bound with arbitrarily small enlargement -/

@[expose] public section
open Set Manifold Real Metric Filter Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

set_option backward.isDefEq.respectTransparency false in
/-- Uniform enlargement on nearby fibers.
Normalize the coordinate vectors on the compact unit sphere of one trivialization. -/
theorem fiber_bound (p : M) (F : TangentBundle I₃ M → ℝ)
    (hc : letI := A.smooth; ∀ v, ContinuousAt F ⟨p,v⟩)
    (hh : ∀ q, ∀ t : ℝ, 0 ≤ t → ∀ v, F ⟨q,t • v⟩ = t * F ⟨q,v⟩)
    (hp : ∀ v, F ⟨p,v⟩ ≤ A.len p v) {C : ℝ} (hC : 1 < C) :
    ∀ᶠ q in 𝓝 p, ∀ v, F ⟨q,v⟩ ≤ C * A.len q v := by
  let := A.smooth
  let e := trivializationAt Space (TangentSpace I₃) p
  have he : p ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  let g (z : M × Space) : TangentBundle I₃ M := ⟨z.1,e.symmL ℝ z.1 z.2⟩
  have hu : ∀ᶠ q in 𝓝 p, ∀ w ∈ sphere (0:Space) 1,
      F (g (q,w)) ≤ C * A.len q (e.symmL ℝ q w) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro w hw
    have hn : e.symmL ℝ p w ≠ 0 := by
      intro hz
      have hw' := e.continuousLinearMapAt_symmL (R := ℝ) he w
      rw [hz,map_zero] at hw'
      simp [← hw'] at hw
    have hg : ContinuousAt g (p,w) := by
      apply (e.toOpenPartialHomeomorph.continuousAt_symm
        (show (p,w) ∈ e.target from e.mem_target.mpr he)).congr
      filter_upwards [continuousAt_fst (p := (p,w)) (e.open_baseSet.mem_nhds he)] with z hz
      unfold g
      rw [e.symmL_apply hz,e.mk_symm hz]
    have ht : ContinuousAt (fun z : M × Space => A.len z.1 (e.symmL ℝ z.1 z.2)) (p,w) :=
      A.len_continuous hg
    have hF : ContinuousAt (F ∘ g) (p,w) := (hc (e.symmL ℝ p w)).comp (f := g) hg
    exact (hF.eventually_lt (ht.const_mul C)
      ((hp _).trans_lt (lt_mul_of_one_lt_left (A.len_pos _ hn) hC))).mono fun _ h => h.le
  filter_upwards [hu,e.open_baseSet.mem_nhds he] with q hq he'
  intro v
  by_cases hv : v = 0
  · subst v
    exact (show F ⟨q,0⟩ ≤ 0 by simpa using (hh q 0 le_rfl 0).le).trans
      (mul_nonneg (zero_lt_one.trans hC).le (A.len_nonneg _ _))
  let w := e.continuousLinearMapAt ℝ q v
  have heq : e.symmL ℝ q w = v := e.symmL_continuousLinearMapAt (R := ℝ) he' v
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (fun h => hv (by rw [← heq,h,map_zero]))
  have hh' := hq (‖w‖⁻¹ • w) (by rw [mem_sphere,dist_zero_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw),inv_mul_cancel₀ hw.ne'])
  unfold g at hh'
  dsimp only at hh'
  rw [map_smul,heq,hh q _ (inv_pos.mpr hw).le,A.len_smul,abs_of_pos (inv_pos.mpr hw),
    mul_left_comm C] at hh'
  exact le_of_mul_le_mul_left hh' (inv_pos.mpr hw)

end Flows.Anosov.Flow
