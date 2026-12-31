module

public import Flows.Anosov.RelativeMotion.RelativeWeights

/-! # Pullback of the annihilating form -/

@[expose] public section
open Set Filter Real Metric Manifold
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b c : Chart M} {T : ℝ} {z : Coordinates}
    {n i : ℕ} {S : Itinerary A n}

/-- Invariance in charts.
Retain the time component of the derivative when changing charts. -/
theorem form_flight (hb : A.Adapted b) (hc : A.Adapted c) (hz : z ∈ domain A b c T)
    (v : ℝ × ℝ) :
    let F := flight A b c T
    let w := fderiv ℝ F z (v,0)
    A.pull b z.1 v = (A.coefficients c).linear (F z).1 w.1 + w.2 := by
  have hq : A.act T (b.symm z) ∈ c.source := hz.2
  have hs := (A.spatial T).mdifferentiable (by decide) (b.symm z)
  have ht := (hc.forward hq).comp (b.symm z) hs
  have hh := mfderiv_comp_apply z ht (hb.back hz.1) (v,0)
  rw [mfderiv_comp_apply _ (hc.forward hq) hs,mfderiv_eq_fderiv] at hh
  have h := hc.coordinates hq (mfderiv I₃ I₃ (A.act T) (b.symm z)
    (mfderiv Iᶜ I₃ b.symm z (v,0)))
  rw [A.θ_invariant,hb.pull (u := z.1) (t := z.2) hz.1,add_zero] at h
  dsimp only
  change A.pull b z.1 v = (A.coefficients c).linear (c (A.act T (b.symm z))).1
    (fderiv ℝ ((c ∘ A.act T) ∘ b.symm) z (v,0)).1 +
    (fderiv ℝ ((c ∘ A.act T) ∘ b.symm) z (v,0)).2
  have he : fderiv ℝ ((c ∘ A.act T) ∘ b.symm) z (v,0) = Adapted.chartVector c
      (A.act T (b.symm z)) (mfderiv I₃ I₃ (A.act T) (b.symm z)
        (mfderiv Iᶜ I₃ b.symm z (v,0))) := hh
  rw [he]
  exact h

/-- Stable derivative of the time change.
Differentiate along the second coordinate at a fixed initial height. -/
theorem dy_time (hi : i < n) (hz : z ∈ ball (S.center i) (S.radius i)) :
    Mixed.dy (S.a i) z.1 =
      -(fderiv ℝ (flight A (S.W i).b (S.W (i+1)).b 1) z ((0,1),0)).2 := by
  let F := flight A (S.W i).b (S.W (i+1)).b 1
  let E := fun u : ℝ × ℝ => (u,z.2)
  have hd := (hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) z.2 z.1)
  have hf := flight_diff (S.W i).adapted (S.W (i+1)).adapted (S.overlap i hi hz)
  have he : S.a i =ᶠ[𝓝 z.1] (fun u => 1+z.2-(F (E u)).2) := by
    have ht : Tendsto E (𝓝 z.1) (𝓝 z) := continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [ht (isOpen_ball.mem_nhds hz)] with u hu
    exact S.time_eq hi hu
  have hh := (hf.hasFDerivAt.snd.comp (f := E) z.1 hd).const_sub (1+z.2)
  exact DFunLike.congr_fun (he.fderiv_eq.trans hh.fderiv) (0,1)

end Flows.Anosov.Relative
