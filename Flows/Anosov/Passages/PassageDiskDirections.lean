module

public import Flows.Anosov.Passages.PassageChain
public import Flows.Anosov.Passages.PassageDiskAngles

/-! # Slope equations for the smooth disk coordinates -/

@[expose] public section
open Set Filter Manifold
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal Flow.Adapted Charts Mixed
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b d : Chart M} {p : M} {η h : ℝ} {z : ℝ × ℝ}

/-- Slope identities.
Relate the coordinate surface derivatives to the projected strong directions. -/
theorem slope_identities (hb : Smooth b) (hd : A.Adapted d)
    (ha : Aligned A b A.stable A.unstable p) (hq : p ∈ d.source) (hz : d p = (z,0))
    (hf : DifferentiableAt ℝ (b ∘ d.symm) (z,0))
    (hs : ∀ᶠ w in 𝓝 z, (b (d.symm (w,0))).2 = h)
    {v w : TangentSpace I₃ p} (hv : v ∈ A.stable p) (hw : w ∈ A.unstable p)
    (hn : plane A b p v ≠ 0) (hn' : plane A b p w ≠ 0) :
    let u := Prod.snd ∘ surface b d
    let t := Prod.fst ∘ surface b d
    let a := (plane A b p v).2/(plane A b p v).1
    let c := (plane A b p w).1/(plane A b p w).2
    |a| < 1 ∧ |c| < 1 ∧ dy u z = a*dy t z ∧ dx t z = c*dx u z := by
  intro u t a c
  obtain ⟨h₁,h₂⟩ := small_ratio ((aligned_cones ha v hn).1 hv)
  obtain ⟨h₃,h₄⟩ := small_ratio ((aligned_cones ha w hn').2 hw)
  have he := surface_plane hb hd ha.1 hq hz ha.2.1 hf hs
  have ht := (hasFDerivAt_fst.comp z (hf.hasFDerivAt.comp z
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (0:ℝ))))
  have hr : DifferentiableAt ℝ (surface b d) z := ht.differentiableAt
  have hu : fderiv ℝ u z = (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (fderiv ℝ (surface b d) z) := (hasFDerivAt_snd.comp z hr.hasFDerivAt).fderiv
  have ht : fderiv ℝ t z = (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (fderiv ℝ (surface b d) z) := (hasFDerivAt_fst.comp z hr.hasFDerivAt).fderiv
  have ratio {r x y : ℝ} (h : r*y ≠ 0) : x = (r*x)/(r*y)*y := by
    have hx := left_ne_zero_of_mul h
    have hy := right_ne_zero_of_mul h
    field_simp
  refine ⟨h₂,h₄,?_,?_⟩
  · let r := (chartVector d p v).1.2
    have hh : (chartVector d p v).1 = r • ((0,1) : ℝ × ℝ) :=
      Prod.ext (by simp [(hd.stable hq).mp hv]) (by simp [r])
    have h₀ := he v
    rw [hh,map_smul] at h₀
    unfold dy a
    rw [hu,ht,h₀]
    apply ratio
    rw [h₀] at h₁
    exact h₁
  let r := (chartVector d p w).1.1
  have hh : (chartVector d p w).1 = r • ((1,0) : ℝ × ℝ) :=
    Prod.ext (by simp [r]) (by simp [(hd.unstable hq).mp hw])
  have h₀ := he w
  rw [hh,map_smul] at h₀
  unfold dx c
  rw [hu,ht,h₀]
  apply ratio
  rw [h₀] at h₃
  exact h₃

end Flows.Anosov.Passage
