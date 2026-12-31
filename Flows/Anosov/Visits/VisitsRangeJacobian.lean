module

public import Flows.Anosov.Visits.VisitsSegmentJacobian

/-! # Jacobian estimates with a prescribed upper length -/

@[expose] public section
noncomputable section
namespace Flows.Anosov.Visits

section
open Set MeasureTheory Real Filter
open scoped ENNReal Topology
open Flows.Anosov.Flow Relative Records Transverse
open Passage (Reference Volume chartDensity)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Uniform shortening of unstable arcs.
A single backward time suffices throughout the given length range. -/
theorem shorten_range (A : Flow M) {R l L : ℝ} (hR : 0 < R) (hl : 0 < l) (_hL : 0 < L) :
    ∃ s : ℝ, ∃ m > 0, ∀ (S : Set M) (T r : ℝ), A.hasArcLength r (A.act T '' S) →
      r ∈ Icc l L → ∃ r' ∈ Icc m R, A.hasArcLength r' (A.act (T-s) '' S) := by
  obtain ⟨C,c,a,b,hC,hc,ha,_,h⟩ := A.strong_rates
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have ht' := ht.const_mul (C*L)
  rw [mul_zero] at ht'
  obtain ⟨n,hn⟩ := (ht'.eventually (gt_mem_nhds hR)).exists
  change C*L * exp (-(a*n)) < R at hn
  refine ⟨n,c * exp (-b*n) * l,by positivity,?_⟩
  rintro S T r ⟨γ,u,w,hγ,hs,hr⟩ hrr
  obtain ⟨z,_,hz⟩ := hγ.coord_ratio (-n) (left_mem_Icc.mpr hγ.lt.le)
    (right_mem_Icc.mpr hγ.lt.le) hγ.lt
  rw [show A.arcCoord (A.act (-n) ∘ γ) u u = 0 by simp [arcCoord],
      show A.arcCoord γ u u = 0 by simp [arcCoord],sub_zero,sub_zero,hr] at hz
  obtain ⟨hm,hM⟩ := (h n (γ z)).2.2.2.2
  refine ⟨A.un (-n) (γ z) * r,⟨mul_le_mul hm hrr.1 hl.le
    (A.factor_pos A.unstable_line _ _).le,?_⟩,_,u,w,hγ.transport (-n),?_,hz⟩
  · apply (mul_le_mul hM hrr.2 (hl.le.trans hrr.1) (by positivity)).trans
    rw [neg_mul, mul_right_comm C]
    exact hn.le
  · rw [Function.comp_def, ← image_image (A.act (-n)) γ, ← hs, image_image]
    congr 1
    funext p
    rw [A.add]
    congr 1
    ring

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {P : Parameters A} {V : Volume M} {δ : ℝ}

/-- For Lemma 12.2. Jacobian estimates and terminal moments.
The terminal arc can cross several boxes. Its upper and lower length bounds
are fixed before the choice of exponent and constants. -/
theorem range_jacobian (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V)
    (hv : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hm : Regime (∫ x, divergence v x ∂μ) δ) (L : ℝ) (hL : 0 < L) :
    ∀ l > 0,
    let F := signed (divergence v) δ true
    ∃ ρ D d E C : ℝ, ρ ∈ Ioo (0:ℝ) 1 ∧ 0 < D ∧ 0 < d ∧ 0 < E ∧ 0 < C ∧
      (∀ ξ, GeometricArcs B l ξ →
        (∀ a : Bool, a = true ∨ (∫ x, divergence v x ∂μ) = 0 → ∀ t : ℝ, 0 ≤ t →
          (∫⁻ x, ENNReal.ofReal ((exp (-δ*t) * (if a then v.jac t x else (v.jac t x)⁻¹))^ρ)
            ∂ξ) ≤ ENNReal.ofReal (D * exp (-d*t))) ∧
        (∫⁻ x, (improper A F x)^ρ ∂ξ) ≤ ENNReal.ofReal E ∧
        ∀ᵐ x ∂ξ, improper A F x < ∞) ∧
      ∀ U (hU : U ∈ P.s) T S r r' p,
        A.hasArcLength r S → S ⊆ U.outerBox → p ∈ S →
        A.hasArcLength r' (A.act T '' S) → r' ∈ Icc l L →
        let I := projection U '' S
        let ν := (B U hU).ν
        ∀ Q : Set ℝ, interior I ⊆ Q → Q ⊆ I → MeasurableSet Q →
        let νI := (ν Q)⁻¹ • ν.restrict Q
        νI Q = 1 ∧
          (∫⁻ u, (improper A F (A.act T (segmentMap U p u)))^ρ ∂νI) ≤ ENNReal.ofReal C := by
  intro l hl F
  obtain ⟨R,hR,h⟩ := short_jacobian B hp he hμ v hv hm
  obtain ⟨s,m,hm',hs⟩ := shorten_range A hR hl hL
  obtain ⟨ρ,D,d,E,C,hρ,hD,hd,hE,hC,hg,ht⟩ := h (min l m) (lt_min hl hm')
  obtain ⟨_,H,hF⟩ := divergence_holder v hv
  have hu := signed_holder hF δ true
  let K := exp ((H+|δ|)*|s| + (H+|δ|)*|s|)
  have hK : 0 < K := exp_pos _
  refine ⟨ρ,D,d,E,K^ρ*C,hρ,hD,hd,hE,by positivity,?_,?_⟩
  · intro ξ hξ
    apply hg
    rcases hξ with heq | ⟨U,hU,W,hw,r,hr,hW,p,hp',hx⟩
    · exact Or.inl heq
    exact Or.inr ⟨U,hU,W,hw,r,(min_le_left _ _).trans hr,hW,p,hp',hx⟩
  intro U hU T S r r' p h₀ hS h₁ h₂ hr' I ν Q hi hq hQ νI
  obtain ⟨r'',hr'',ht'⟩ := hs S T r' h₂ hr'
  obtain ⟨hν,he'⟩ := ht U hU (T-s) S r r'' p h₀ hS h₁ ht'
    ⟨(min_le_right _ _).trans hr''.1,hr''.2⟩ Q hi hq hQ
  refine ⟨hν,?_⟩
  rw [ENNReal.ofReal_mul (by positivity)]
  apply le_trans _ (mul_le_mul_right he' _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro u
  dsimp only
  rw [← ENNReal.ofReal_rpow_of_nonneg hK.le hρ.1.le, ← ENNReal.mul_rpow_of_nonneg _ _ hρ.1.le]
  apply ENNReal.rpow_le_rpow _ hρ.1.le
  have hx (x : M) : A.act T x = A.act s (A.act (T-s) x) := by
    rw [A.add]
    congr 1
    ring
  rw [hx]
  exact improper_le (fun t _ => (abs_le.mp (shift_bound A (hu.continuous one_pos)
    (fun x => (Real.norm_eq_abs _).symm.trans_le (hu.bound x)) s t _)).2)

end

end Flows.Anosov.Visits
