import Flows.Billiards3D.Transport.EndLocalAngularSplit

/-! # Test derivative through a moving branch -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard Angular Smoothing
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {D : Disk} {k : ℕ} {p : Label} {s ε : ℝ} {H G : J → ℝ}

/-- The label derivative at fixed tilt. -/
theorem label_deriv (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (h : D.RegularAt k p) (s : ℝ) :
    HasFDerivAt (fun u => D.label k (u,p.2) s) (fderiv ℝ (D.sectionMap k p.2) p.1) p.1 := by
  refine ((h.smooth.differentiableAt one_ne_zero).hasFDerivAt.add_const
    (((0,0),s) : J)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hu] with u hy
  exact label_eq (p := (u,p.2)) hy hl k s

/-- Local branch after translating the clock. -/
theorem label_branch (ha : D.T.Adm D.P) (hd : 0 < D.δ) (hε : 0 < ε)
    (hgeo : OrbitMargin D.T D.P D.F D.τ D.g D.z D.δ D.e ε) (hb : ‖D.a‖ ≤ D.e)
    (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1) (h : D.RegularAt k p)
    {i : Fin D.T.k} {z : Fin 3 → ℤ}
    (hc : D.T.IsCol (D.pos k p) i z (D.T.tau1 (D.pos k p)))
    (hcl : D.T.ClearOff {(i,z)} (D.pos k p) (D.T.tau1 (D.pos k p))) (s : ℝ) :
    (fun u => D.label (k+1) (u,p.2) s) =ᶠ[𝓝 p.1]
      EndLocal.branch (D.T.ctr i z) (D.T.radius i) D.P.sf ∘
        (fun u => D.label k (u,p.2) s) := by
  have eq : (D.label k p s).1 = D.pos k p := by rw [label_eq hu hl]; simp [pos]
  have hf := eventually_first_col hc hcl
  rw [← eq] at hf
  filter_upwards [isOpen_ball.mem_nhds hu,
    (label_deriv hu hl h s).continuousAt.fst.eventually hf] with u hy hh
  obtain ⟨h₁,h₂,h₃⟩ := hgeo.rays hε hb u hy p.2 (Ioo_subset_Icc_self hl)
  have ho : (D.label k (u,p.2) s).1 ∈ D.T.Omega := by
    rw [label_eq (p := (u,p.2)) hy hl]
    change (D.sectionMap k p.2 u).1 + (0 : X) ∈ D.T.Omega
    rw [add_zero]
    exact state_omega ha h₁ h₂ h₃ k
  have hz : D.T.IsCol (D.label k (u,p.2) s).1 i z
      (D.T.tau1 (D.label k (u,p.2) s).1) := hh.2.symm ▸ hh.1
  exact (lift_step ha hd hε hgeo hb k (u,p.2) s).symm.trans
    (EndLocal.branch_return (a := D.label k (u,p.2) s) ha ho hz).symm

/-- The clock term vanishes on a flat test. -/
theorem angular_derivative (ha : D.T.Adm D.P) (hd : 0 < D.δ) (hε : 0 < ε)
    (hgeo : OrbitMargin D.T D.P D.F D.τ D.g D.z D.δ D.e ε) (hb : ‖D.a‖ ≤ D.e)
    (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1) (h : D.RegularAt k p)
    {i : Fin D.T.k} {z : Fin 3 → ℤ}
    (hc : D.T.IsCol (D.pos k p) i z (D.T.tau1 (D.pos k p)))
    (hcl : D.T.ClearOff {(i,z)} (D.pos k p) (D.T.tau1 (D.pos k p)))
    (hh : ContDiff ℝ 1 H) (hf : FlatAt H (D.label (k+1) p s)) :
    fderiv ℝ H (D.label (k+1) p s)
      (fderiv ℝ (flowOne (D.T.ctr i z) (D.T.radius i)
        (D.T.tau1 (D.pos k p)+D.P.sf)) (D.pos k p) (0,D.angle k p),0) =
      fderiv ℝ (fun u => H (D.label (k+1) (u,p.2) s)) p.1 (D.displacement k p) +
      angularTest H (D.label (k+1) p s) (D.angle (k+1) p) := by
  let x := D.label k p s
  let B := EndLocal.branch (D.T.ctr i z) (D.T.radius i) D.P.sf
  have he := label_branch ha hd hε hgeo hb hu hl h hc hcl s
  have hy : D.label (k+1) p s = B x := he.eq_of_nhds
  have hx : x.1 = D.pos k p := by unfold x; rw [label_eq hu hl]; simp [pos]
  obtain ⟨v,hv,t,ht⟩ := split_angle h hc
  rw [hv,show ∀ a b : X, (a+b,(0:ℝ)) = (a,(0:ℝ))+(b,0) by simp,map_add]
  apply congrArg (· + angularTest H (D.label (k+1) p s) (D.angle (k+1) p))
  have hc' : D.T.IsCol x.1 i z (D.T.tau1 x.1) := hx.symm ▸ hc
  have hr := D.T.radius_pos i
  have hi := hc'.inner_normal_neg
  have hB : DifferentiableAt ℝ B x :=
    (EndLocal.branch_smooth (hit hc') hr hi D.P.sf).differentiableAt one_ne_zero
  have hd' := ((hB.hasFDerivAt.comp p.1 (label_deriv hu hl h s)).congr_of_eventuallyEq he)
  have hd'' := ((hh.differentiable one_ne_zero _).hasFDerivAt.comp p.1 hd').fderiv
  unfold B at hy
  erw [hd'']
  simp only [Prod.mk.eta]
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ht,← hx,
    map_add,map_smul,EndLocal.branch_zero (hit hc') hr hi,smul_zero,add_zero,
    EndLocal.branch_deriv (hit hc') hr hi,← hy,map_add,map_smul]
  unfold Smoothing.FlatAt at hf
  rw [hf,smul_zero,add_zero]
  rfl

end Flows.Billiards3D.Front.Rotation.Transport.Disk
