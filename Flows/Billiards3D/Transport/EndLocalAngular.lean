import Flows.Billiards3D.Transport.EndLocalAngularWeight

/-! # One weighted test on the original disk -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard Angular Smoothing
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {D : Disk} {k : ℕ} {p : Label} {s ε : ℝ} {H G : J → ℝ}

/-- Pullback of an angular test.
The translated label set includes both endpoint tilts. The angular
identity uses the interior tilts and differentiates only the disk variable. -/
theorem weighted_angular (ha : D.T.Adm D.P) (hd : 0 < D.δ) (he : 0 < D.e)
    (hw : D.θ ∈ Ioo (0:ℝ) 1) (h₀ : width D.δ D.e D.θ 0 ≤ min (1/2) (D.P.κ^2))
    (hε : 0 < ε) (hgeo : OrbitMargin D.T D.P D.F D.τ D.g D.z D.δ D.e ε)
    (hb : ‖D.a‖ ≤ D.e)
    (hr : ∀ p : Label, p.1 ∈ ball D.z D.δ → p.2 ∈ Ioo (0:ℝ) 1 →
      (∀ i < k, D.cut i p ≠ 0) → D.RegularAt k p)
    (hh : ContDiff ℝ 1 H)
    (hH : ∀ x : Label × ℝ, (∀ i < k+1, χ D.T D.P D.F D.τ D.g D.z D.a D.δ D.e D.θ i x.1 ≠ 0) →
      |x.2| ≤ D.δ → Smoothing.FlatAt H (D.label (k+1) x.1 x.2)) :
    ∃ G : J → ℝ, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧
      (∀ x : Label × ℝ, (∀ i < k, χ D.T D.P D.F D.τ D.g D.z D.a D.δ D.e D.θ i x.1 ≠ 0) →
        |x.2| ≤ D.δ → Smoothing.FlatAt G (D.label k x.1 x.2) ∧
        G (D.label k x.1 x.2) = χ D.T D.P D.F D.τ D.g D.z D.a D.δ D.e D.θ k x.1 * H (D.label (k+1) x.1 x.2)) ∧
      ∀ p : Label, p.1 ∈ ball D.z D.δ → p.2 ∈ Ioo (0:ℝ) 1 → ∀ s : ℝ, |s| ≤ D.δ →
      angularTest G (D.label k p s) (D.v k p) =
      angularTest H (D.label (k+1) p s) (D.v (k+1) p) +
      D.Z k p * H (D.label (k+1) p s) +
      fderiv ℝ (fun u => H (D.label (k+1) (u,p.2) s)) p.1 (D.Y k p) := by
  have hs : width D.δ D.e D.θ k ∈ Ioc (0:ℝ) (1/2) :=
    ⟨width_pos hd he hw.1 k,(width_le hd he hw k).1.trans (le_min_iff.mp h₀).1⟩
  obtain ⟨hc,hS,hk,hnext⟩ := compact_histories ha hd he hw h₀ le_rfl hε hgeo hb k
  obtain ⟨G,hg,hg',h⟩ := weighted_return ha hS hs hc hh
    (fun y hy hy' => flat_history (a := D.a) (n := k+1) hh hH _ (hnext y hy hy'))
  refine ⟨G,hg,hg',?_,?_⟩
  · rintro ⟨p,s⟩ hp hs
    obtain ⟨h₁,h₂,_⟩ := h _ (hk p hp s hs)
    exact ⟨h₁,h₂.trans (congrArg (fun y => χ D.T D.P D.F D.τ D.g D.z D.a D.δ D.e D.θ k p * H y)
      (lift_step ha hd hε hgeo hb k p s))⟩
  intro p hu hl s htime
  apply weight_angle hl
  intro hn
  have hp := weight_prefix hn
  have hreg := hr p hu hl hp
  let y := D.label k p s
  have hy := hk p (fun i hi => (cut_label hu hl i).trans_ne (hp i hi)) s htime
  have hx : y.1 = D.pos k p := by unfold y; rw [label_eq hu hl]; simp [pos]
  have hy' : (D.T.Fb D.P.sf y.1,y.2+D.T.tau1 y.1+D.P.sf) = D.label (k+1) p s :=
    lift_step ha hd hε hgeo hb k p s
  obtain ⟨i,z,hi⟩ := isCol_tau1 (ha.const.flight y.1 (EndLocal.regular ha hS hy).1).1
  have hperp : ⟪D.angle k p,y.1.2⟫ = 0 := hx.symm ▸ hreg.perp
  have ht := (h y hy).2.2 i z hi (D.angle k p) hperp
  rw [hy',hx] at ht
  refine ⟨_,ht,?_⟩
  intro hcut
  have hcy : globalCut D.T D.P (width D.δ D.e D.θ k) y.1 ≠ 0 := by rw [hx]; exact hcut
  have hcl := EndLocal.clear hS ha hs.1 (a := y) ⟨hy,subset_closure ⟨hy,hcy⟩⟩ hi
  rw [hx] at hi hcl
  refine angular_derivative ha hd hε hgeo hb hu hl hreg hi hcl hh ?_
  rw [← hy']
  exact flat_history (a := D.a) (n := k+1) hh hH _ (hnext y hy hcy)

end Flows.Billiards3D.Front.Rotation.Transport.Disk
