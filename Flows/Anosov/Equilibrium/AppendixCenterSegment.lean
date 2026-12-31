module

public import Flows.Anosov.Equilibrium.AppendixCenterTime

/-! # The unstable center arc on an interval larger than the closed labels -/

@[expose] public section
open Set Manifold Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Relative Visits Transverse Adapted
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} {x : ℝ}

/-- An unstable tangent at one parameter.
Subtract the fixed height at the point of differentiation to stay inside the chart.
Restore that height by the fixed-time differential. -/
theorem horizontal_tangent {y : ℝ} {H : ℝ → ℝ} (hp : ((x,y),(0:ℝ)) ∈ U.b.target)
    (hc : ContDiffAt ℝ 1 H x) (hd : HasDerivAt H (-(A.coefficients U.b).P x y) x) :
    let γ := fun z => A.act (H z) (disk U.b (z,y))
    ContMDiffAt I₁ I₃ 1 γ x ∧ curveVelocity γ x ∈ A.unstable (γ x) ∧
      0 < A.arcSpeed γ x := by
  intro γ
  let T := fun z => H z - H x
  let u := ((0:ℝ),y)
  let v := ((1:ℝ),y)
  have hvu : v-u = ((1:ℝ),(0:ℝ)) := by ext <;> simp [v,u]
  have he (z : ℝ) : side u v z = (z,y) := by ext <;> simp [side,v,u]; ring
  let σ := fun z => U.b.symm (side u v z,T z)
  have hi : (side u v x,T x) ∈ U.b.target := by simpa only [he,T,sub_self] using hp
  have ht : HasDerivAt T (-A.along U.b u v x) x := by
    rw [along,he,hvu]
    exact hd.sub_const _
  have hf : ContDiff ℝ 1 (side u v) := by unfold side; fun_prop
  have hk := hf.contDiffAt.prodMk (hc.sub (contDiffAt_const (c := H x)))
  have hs : ContMDiffAt I₁ I₃ 1 σ x :=
    (U.adapted.2.2.1.contMDiffAt (U.b.open_target.mem_nhds hi)).comp x hk.contMDiffAt
  have hw := congrArg Prod.fst (U.adapted.velocity ht hi)
  rw [hvu] at hw
  have hv : curveVelocity σ x ∈ A.unstable (σ x) := by
    refine (U.adapted.unstable (U.b.map_target hi)).mpr ⟨?_,congrArg Prod.snd hw⟩
    exact (U.adapted.segment (γ := σ) ht hi EventuallyEq.rfl).trans (add_neg_cancel _)
  have hn : 0 < A.arcSpeed σ x := by
    apply A.len_pos
    intro hz
    change (chartVector U.b (σ x) (mfderiv I₁ I₃ σ x 1)).1 = ((1:ℝ),(0:ℝ)) at hw
    rw [hz,chartVector,map_zero] at hw
    exact zero_ne_one (congrArg Prod.fst hw)
  have hg : γ =ᶠ[𝓝 x] A.act (H x) ∘ σ := by
    have hq : ContinuousAt (fun z => (side u v z,T z)) x := hk.continuousAt
    filter_upwards [hq (U.b.open_target.mem_nhds hi)] with z hz
    change (side u v z,T z) ∈ U.b.target at hz
    simp only [Function.comp_apply,σ,γ,disk]
    rw [U.adapted.2.2.2.1 _ _ hz,A.add,he,show H x + T z = H z by unfold T; ring]
  let τ := A.act (H x) ∘ σ
  have hs' : ContMDiffAt I₁ I₃ 1 τ x :=
    (((A.spatial _).of_le (by decide : (1:WithTop ℕ∞) ≤ 3)) _).comp x hs
  have hτ : curveVelocity τ x = A.push (H x) (σ x) (curveVelocity σ x) :=
    mfderiv_comp_apply x ((A.spatial _).mdifferentiable (by decide) _)
      (hs.mdifferentiableAt one_ne_zero) 1
  have hm : curveVelocity γ x = curveVelocity τ x := by
    unfold curveVelocity
    rw [hg.mfderiv_eq]
    rfl
  refine ⟨hs'.congr_of_eventuallyEq hg,?_,?_⟩
  · rw [hm,hτ,hg.eq_of_nhds]
    exact (A.invariant _ _ _).2.mp hv
  change 0 < A.len (γ x) (curveVelocity γ x)
  rw [hm,hτ,hg.eq_of_nhds]
  exact (mul_pos (A.factor_pos A.unstable_line _ _) hn).trans_eq
    (A.factor_spec A.unstable_line _ _ _ hv).symm

/-- A shifted tangent at one parameter.
Subtract the fixed height at the point of differentiation to stay inside the chart.
Restore that height by the fixed-time differential. -/
theorem center_tangent {H : ℝ → ℝ} (hp : ((x,(0:ℝ)),(0:ℝ)) ∈ U.b.target)
    (hc : ContDiffAt ℝ 1 H x) (hd : HasDerivAt H (-(A.coefficients U.b).P x 0) x) :
    let γ := fun z => A.act (H z) (disk U.b (z,0))
    ContMDiffAt I₁ I₃ 1 γ x ∧ curveVelocity γ x ∈ A.unstable (γ x) ∧
      0 < A.arcSpeed γ x := by
  exact horizontal_tangent hp hc hd

/-- A longer horizontal segment.
The full closed interval of labels lies inside the chosen parameter interval. -/
theorem horizontal_segment {y : ℝ} (hy : y ∈ labels U) :
    ∃ r > 2*U.r, A.UnstableSegment (fun x => (outer_origin U).oU x y) (-r) r := by
  obtain ⟨s,hs,g⟩ := horizontal_time hy
  obtain ⟨r,hr,hr'⟩ := exists_between hs
  have hh (x) (hx : x ∈ Icc (-r) r) :=
    g x ⟨(neg_lt_neg hr').trans_le hx.1,hx.2.trans_lt hr'⟩
  have hk (x) (hx : x ∈ Icc (-r) r) :=
    horizontal_tangent (U := U) (hh x hx).1 (hh x hx).2.1 (hh x hx).2.2
  exact ⟨r,hr,by linarith [U.pos],fun x hx => (hk x hx).1,
    fun x hx => (hk x hx).2.1,fun x hx => (hk x hx).2.2⟩

/-- A longer regular center segment.
The full closed interval of labels lies inside the chosen parameter interval. -/
theorem center_segment (U : Passage.Box A) :
    ∃ r > 2*U.r, A.UnstableSegment (fun x => (outer_origin U).oU x 0) (-r) r := by
  exact horizontal_segment (U := U) (y := 0) (Metric.mem_closedBall_self (by linarith [U.pos]))

end Flows.Anosov.Flow
