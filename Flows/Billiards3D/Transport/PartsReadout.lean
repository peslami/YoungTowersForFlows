import Flows.Billiards3D.Transport.PartsDisplacement

/-! # Signed free flight back to a chart on the current front -/

open Billiard3D MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Chart
open Angular

/-- Projection to chart coordinates. -/
def readout (W : StdGraph) : E3 →L[ℝ] E2 :=
  projE.comp W.rot.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Projection norm. -/
theorem readout_norm (W : StdGraph) : ‖readout W‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
  rw [one_mul]
  exact (norm_projE_le (W.rot.symm v)).trans (W.rot.symm.norm_map _).le

/-- The signed displacement in chart coordinates. -/
def shift (x : (E3 →L[ℝ] E2) × ℝ × End3) : E3 →L[ℝ] E2 :=
  x.1.comp (1 + x.2.1 • x.2.2)

/-- Exact reconstruction of a transported displacement. -/
theorem shifted_vector (W : StdGraph) (u : E2) (s : ℝ) (K : End3)
    (y : E3) (hy : ⟪y,W.vel u⟫ = 0) (hk : ⟪K y,W.vel u⟫ = 0) :
    W.dpos u (shift (readout W,s,K) y) = y + s • K y := by
  apply StdGraph.dpos_projE (u := y+s • K y)
  rw [inner_add_left,real_inner_smul_left,hy,hk,mul_zero,add_zero]

/-- Joint derivative of paired inputs. -/
theorem pair_bound {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : E2 → V} {g : E2 → W} {u : E2} {D : ℝ}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u)
    (h₁ : ‖fderiv ℝ f u‖ ≤ D) (h₂ : ‖fderiv ℝ g u‖ ≤ D) :
    ‖fderiv ℝ (fun x => (f x,g x)) u‖ ≤ D := by
  rw [(hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv,
    ContinuousLinearMap.opNorm_prod,Prod.norm_def]
  exact max_le h₁ h₂

/-- Uniform bounds for the chart displacement operator. -/
theorem shift_bound (U L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : StdGraph) (s : E2 → ℝ) (K : E2 → End3) (u : E2) (D : ℝ),
      |s u| ≤ U → ‖K u‖ ≤ L → DifferentiableAt ℝ s u → DifferentiableAt ℝ K u →
      ‖fderiv ℝ s u‖ ≤ D → ‖fderiv ℝ K u‖ ≤ D →
      let R := fun v => shift (readout W,s v,K v)
      DifferentiableAt ℝ R u ∧ ‖R u‖ ≤ C ∧ ‖fderiv ℝ R u‖ ≤ C*D := by
  let S := closedBall (0:E3 →L[ℝ] E2) 1 ×ˢ closedBall (0:ℝ) U ×ˢ closedBall (0:End3) L
  have hs : IsCompact S := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hd : ContDiff ℝ 1 shift :=
    contDiff_fst.clm_comp (contDiff_const.add (contDiff_snd.fst.smul contDiff_snd.snd))
  obtain ⟨C,hc,h⟩ := Reflection.compact_bound hs (fun _ _ => hd.contDiffAt)
  refine ⟨C,hc,?_⟩
  intro W s K u D ht hk ds dk ht' hk'
  let X := fun v => (readout W,s v,K v)
  have hx : X u ∈ S := by
    simpa [X,S,Real.norm_eq_abs] using And.intro (readout_norm W) (And.intro ht hk)
  have hX : DifferentiableAt ℝ X u :=
    (differentiableAt_const _).prodMk (ds.prodMk dk)
  have hX' : ‖fderiv ℝ X u‖ ≤ D := by
    exact pair_bound (f := fun _ => readout W) (differentiableAt_const _) (ds.prodMk dk)
      (by simpa using (norm_nonneg _).trans ht') (pair_bound ds dk ht' hk')
  have hd' := hd.differentiable one_ne_zero (X u)
  refine ⟨hd'.comp u hX,(h _ hx).1,?_⟩
  change ‖fderiv ℝ (shift ∘ X) u‖ ≤ _
  rw [fderiv_comp _ hd' hX]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (h _ hx).2 hX' (norm_nonneg _) hc)

end Flows.Billiards3D.Front.Rotation.Chart
