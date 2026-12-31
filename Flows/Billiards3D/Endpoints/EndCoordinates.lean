import Flows.Billiards3D.Endpoints.EndSmooth
import Flows.Billiards3D.Endpoints.FiniteFlux

/-! # The differentiable chart and product area formula on the shifted section -/

open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {z : Word T} {n : ℕ} {q v w : E3} {x : E3 × E3}

/-- The centered inverse is continuously differentiable.
Recover the initial state from the endpoint pair, take the first
half of the prescribed flights and translate to the canonical cell. -/
theorem inverse_smooth (hT : T.FiniteHorizon) (hn : 0 < n)
    {W : E3 × E3 → E3 × E3}
    (hw : ∀ p, Segment (some n) T z p →
      W ((p (-(n:ℤ))).1,(p n).1) = periodic z (p 0)) :
    ContDiffOn ℝ 1 W (endRange z n) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨f,h₀,hf,h⟩ := ends_local hT hn hx
  let F := periodic z ∘ shoot z (-(n:ℤ)) n ∘ f
  have hs : ContDiffAt ℝ 1 F (ends T n x) := by
    have hc : ContDiff ℝ 1 (periodic z) := by unfold periodic flow0 tshift; fun_prop
    have hd : ContDiffAt ℝ 1 (shoot z (-(n:ℤ)) n) (f (ends T n x)) := by
      rw [h₀]
      exact (shoot_eq hT (passage_shorten hx (Nat.le_add_right n n))).2
    exact hc.contDiffAt.comp _ (hd.comp _ hf)
  have hm : endRange z n ⊆ walls z n := by
    rintro _ ⟨y,hy,rfl⟩
    exact ends_walls hT hy
  refine hs.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ ⟨x,hx,rfl⟩
  filter_upwards [h.filter_mono (nhdsWithin_mono _ hm)] with y hy
  have he := hw _ (record_segment hT hy.1)
  rw [record_start,record_end,record_middle] at he
  have hw' : W (ends T n (f y)) = mid z n (f y) := he
  rw [hy.2] at hw'
  rw [hw']
  unfold F mid
  rw [Function.comp_apply,Function.comp_apply,
    (shoot_eq hT (passage_shorten hy.1 (Nat.le_add_right n n))).1]

/-- The finite endpoint chart at positive radius.
The original and image sets are relatively open, the chart and its
inverse have class $C^1$, and the same inverse gives the normalized
identity for every nonnegative measurable test. -/
theorem endpoint_coordinates (hT : T.FiniteHorizon) (z : Word T) (n : ℕ) :
    let m := n+1
    (∀ x ∈ finiteWindow z m, x ∈ T.Sigma (offset T) ∧
      finiteWindow z m ∈ 𝓝[T.Sigma (offset T)] x) ∧
    (∀ y ∈ endRange z m, y ∈ walls z m ∧ endRange z m ∈ 𝓝[walls z m] y) ∧
    BijOn (endpointChart z m) (finiteWindow z m) (endRange z m) ∧
    ContDiffOn ℝ 1 (endpointChart z m) (finiteWindow z m) ∧
    ∃ W D, FiniteCoordinates z n W D ∧
      InvOn W (endpointChart z m) (finiteWindow z m) (endRange z m) ∧
      ContDiffOn ℝ 1 W (endRange z m) := by
  intro m
  have hn : 0 < m := Nat.succ_pos n
  obtain ⟨W,D,h⟩ := finite_flux hT z n
  have hw : ∀ p, Segment (some m) T z p →
      W ((p (-(m:ℤ))).1,(p m).1) = periodic z (p 0) := by
    simpa only [m,Nat.cast_add,Nat.cast_one] using h.2.2.2.1
  refine ⟨fun _ hx => finiteWindow_open hT hx,?_,chart_bijective hT z hn,chart_smooth hT z m,
    W,D,h,chart_inverse hT hn hw,inverse_smooth hT hn hw⟩
  intro y hy
  refine ⟨?_,endRange_open hT hn hy⟩
  obtain ⟨x,hx,rfl⟩ := hy
  exact ends_walls hT hx

end Flows.Billiards3D.Section.Polygon
