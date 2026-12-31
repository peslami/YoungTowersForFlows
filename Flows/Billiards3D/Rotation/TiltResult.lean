import Flows.Billiards3D.Rotation.TiltSigned
import Flows.Billiards3D.Transport.EndLocalResult
import Flows.Billiards3D.Landing.FrontAssembly

/-! # Rotation from the signed section identities -/

open Billiard3D MeasureTheory Set Filter Metric Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Motion Guard Smoothing
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a : E2} {δ d L C e t θ M q A B D : ℝ} {m ψ : E2 → ℝ} {κ : ℝ → ℝ}
    {hT : T.FiniteHorizon} {G : Phase T → ℝ}

/-- For Proposition 22.7. The square-root estimate from signed transport.
The radii and the observation threshold are chosen before the front,
plane, disk, kernels and test. -/
theorem tilt_of_signed {h K : ℝ} (hp : FrontClass T P h) (hT : T.FiniteHorizon)
    (hK : 0 ≤ K) (hc : 0 ≤ C) (hw : ∀ L : ℝ, 0 ≤ L → SignedCharts T P h L C) :
    DiskTilt hT P h K C := by
  have ha := hp.adm
  obtain ⟨L,hL,hreg⟩ := regular P h hK
  obtain ⟨R,r,θ,q,lam,A,B,hR,hr,hθ,hq,hl,hle,hA,hB,hs⟩ := hw L hL
  obtain ⟨U,u,hU,hu,ho⟩ := uniform_orbit_margin ha hp.advance hL
  obtain ⟨_,_,_,_,hb,_,hg⟩ := hp.growth
  obtain ⟨V,v,D,hV,hv,hD,hf⟩ := discarded ha hp.small hb.le hg hp.advance hK
  obtain ⟨W,hW,hx⟩ := EndLocal.local_test ha
  let J₀ := comparisonCost C D B (W*(Real.pi*A)) q θ
  let ε := min (min r u) (min v (min (P.κ^2) (1/2)))
  have hκ := P.κ_pos
  have hsf := P.sf_pos
  refine ⟨max R (max U V),ε,max J₀ (P.sf+1),hR.trans_le (le_max_left _ _),
    by unfold ε; positivity,lt_of_lt_of_le (by positivity) (le_max_right _ _),?_⟩
  intro ℓ hℓ h₁ F hF z δ e hd hδ he he' hi m ψ κ hk hk' hm hm' G M hG t ht a ha'
  have hε : ε ≤ 1/2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hd' : δ ≤ 1 := by linarith
  have he₁ : e ≤ δ := he'.trans (mul_le_of_le_one_left hd.le (by linarith))
  have h₀ : width δ e θ 0 ≤ δ := by
    rw [width,pow_zero,mul_one]
    exact Real.sqrt_le_iff.mpr ⟨hd.le,by nlinarith⟩
  have hcut := h₀.trans hδ
  have hu' : ε ≤ u := (min_le_left _ _).trans (min_le_right _ _)
  have hr' : ε ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hv' : ε ≤ v := (min_le_right _ _).trans (min_le_left _ _)
  have hκ' : ε ≤ P.κ^2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have htime := (le_max_right _ _).trans ht
  have hsub (b : ℝ) (h : b ≤ max R (max U V)) :
      ball z (b*δ) ⊆ domain F ℓ :=
    (ball_subset_ball (mul_le_mul_of_nonneg_right h hd.le)).trans hi
  obtain ⟨i,w,hin⟩ := hℓ.patches ha hp.advance.2.1 hF (hreg ℓ F hF h₁)
  have hsig := hs _ _ _ z a δ e i w ⟨hd,hδ.trans hr'⟩
    ⟨he,he'.trans (mul_le_mul_of_nonneg_right hr' hd.le)⟩
    (hin z _ (hsub R (le_max_left _ _)))
    ⟨ℓ,hF,hsub R (le_max_left _ _),rfl,rfl⟩ m ψ κ hk hk' hm hm' ha'
  have hor := ho _ _ _ z δ e i w ⟨hd,hδ.trans hu'⟩ he₁
    (hin z _ (hsub U ((le_max_left _ _).trans (le_max_right _ _))))
  have hguard := hf ℓ hℓ h₁ F hF z a δ e θ ⟨hd,hδ.trans hv'⟩ ⟨he,he₁⟩ hθ ha'
    (hsub V ((le_max_right _ _).trans (le_max_right _ _)))
  have htest := hsig.compare (t := t) ha ⟨hd,hd'⟩ (le_mul_of_one_le_left hd.le hR.le)
    (hin z _ (hsub R (le_max_left _ _))).regular ha' ⟨he,he₁⟩ hu hor hk hc hk' hG
    ((add_le_add le_rfl hd').trans htime) hq hθ hl.1.le hle hA hB hD hW.le (hcut.trans hκ') (hcut.trans hε)
    hguard (fun hS hσ => hx hS hσ hG)
  exact htest.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left J₀ _) (zero_le_one.trans hG.constant))
    (Real.sqrt_nonneg _))

end Flows.Billiards3D.Front.Rotation.Transport
