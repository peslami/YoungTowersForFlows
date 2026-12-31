module

public import Flows.Anosov.Conformal.AppendixLeaf

/-! # Cost of shortening a terminal ball -/

@[expose] public section
open Set Filter MeasureTheory Real Function Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {φ : M → ℝ} {α K a R P r σ t : ℝ}

/-- Change in duration. On a signed interval the supremum
of the potential and the pressure control the cost difference. -/
theorem logCost_change (A : Flow M) (hφ : HolderControl φ α K) (hα : 0 < α)
    (p : M) (P s t : ℝ) :
    |A.logCost φ P s p - A.logCost φ P t p| ≤ (K + |P|) * |s-t| := by
  have ht := Visits.total_add A (hφ.continuous hα) t (s-t) p
  rw [add_sub_cancel] at ht
  rw [logCost,logCost,ht,show ∀ x y : ℝ, x+y-s*P-(x-t*P) = y-P*(s-t) by
    intros; ring, add_mul, ← abs_mul]
  exact (abs_sub _ _).trans (add_le_add
    (Visits.total_bound A (fun x => by simpa using hφ.bound x) _ _) le_rfl)

/-- Small uniform tail. Wait a common amount of time
after each translation, allowing either sign of the shift. -/
theorem cost_tail (A : Flow M) (hφ : HolderControl φ α K)
    (hα : 0 < α) (ha : 0 < a) (hR : 0 ≤ R) (P : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, ∀ p q σ, A.Tracks p q σ a R → ∀ t : ℝ, L ≤ t-σ →
      A.logCost φ P (t-σ) q - A.logCost φ P t p ≤ A.omegaPlus φ P p q σ + ε := by
  have he : Tendsto (fun t : ℝ => K * R^α * (exp (-(a*α)*t) / (a*α))) atTop (𝓝 0) := by
    simpa using (((tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_neg_of_pos (mul_pos ha hα)))).div_const (a*α)).const_mul (K * R^α))
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and
    (he.eventually (gt_mem_nhds hε)))
  refine ⟨L, fun p q σ h t ht => ?_⟩
  obtain ⟨h0,hb⟩ := hL (t-σ) ht
  have hh := (abs_le.mp ((h.tail hφ hα ha hR P (sub_nonneg.mp h0)).trans hb.le)).1
  linarith only [hh]

namespace LeafDistance
variable {D : LeafDistance A X a} {E : LeafDistance A Y a}
    {f : X → Y} {s : X → ℝ} {W : Set X} {x : X}

/-- Holonomy near an initial point. Extend to a
neighborhood with bounded strong stable displacement and continuous shift.
For large durations the image terminal arc has length at most the source
radius plus an arbitrarily small error. -/
structure TransportAt (D : LeafDistance A X a) (E : LeafDistance A Y a)
    (r : ℝ) (f : X → Y) (s : X → ℝ) (W : Set X) (x : X) : Prop where
  tracking : ∃ U ∈ 𝓝 x, ∃ R : ℝ, 0 ≤ R ∧ ContinuousOn f U ∧ ContinuousOn s U ∧
    ∀ p ∈ U, A.Tracks (D.point p) (E.point (f p)) (s p) a R
  length : ∀ η : ℝ, 0 < η → ∃ U ∈ 𝓝 x, ∃ L : ℝ, ∀ p ∈ U, ∀ t ≥ L,
    ∀ q ∈ W, D.d t p q < r → E.d (t-s p) (f p) (f q) ≤ r + η

/-- Logarithmic density. Use the two inclusions of the
intrinsic leaves and the given shift. -/
def density (D : LeafDistance A X a) (E : LeafDistance A Y a) (φ : M → ℝ)
    (P : ℝ) (f : X → Y) (s : X → ℝ) (x : X) :=
  A.omegaPlus φ P (D.point x) (E.point (f x)) (s x)

/-- Continuity at an extended point. Work on the neighborhood
where the displacement admits a common bound. -/
theorem TransportAt.continuous (h : D.TransportAt E r f s W x) (hφ : HolderControl φ α K)
    (hα : 0 < α) (ha : 0 < a) (P : ℝ) :
    ContinuousAt (D.density E φ P f s) x := by
  obtain ⟨U,hu,R,hR,hf,hs,ht⟩ := h.tracking
  have hc : ContinuousOn (D.density E φ P f s) U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact A.omega_continuous hφ hα ha hR (D.continuous.comp continuous_subtype_val)
      (E.continuous.comp (continuousOn_iff_continuous_domRestrict.mp hf))
      (continuousOn_iff_continuous_domRestrict.mp hs) (fun p => ht p p.property) P
  exact hc.continuousAt hu

/-- Uniform shortening. Pulling back by a fixed positive
time absorbs the terminal length error. -/
theorem TransportAt.shorten (h : D.TransportAt E r f s W x) (ha : 0 < a)
    (hr : 0 < r) {δ : ℝ} (hd : 0 < δ) :
    ∃ U ∈ 𝓝 x, ∃ L : ℝ, ∀ p ∈ U, ∀ t ≥ L,
      ∀ q ∈ W, D.d t p q < r → E.d (t-s p-δ) (f p) (f q) < r := by
  have he : 0 < exp (a*δ) * r - r := sub_pos.mpr
    (lt_mul_of_one_lt_left hr (Real.one_lt_exp_iff.mpr (mul_pos ha hd)))
  obtain ⟨U,hu,L,hl⟩ := h.length _ (half_pos he)
  refine ⟨U,hu,L,fun p hp t ht q hq hd' => ?_⟩
  refine (E.contract _ (t-s p) (by linarith) _ _).trans_lt ?_
  rw [show t-s p-(t-s p-δ) = δ by ring, neg_mul, exp_neg, inv_mul_lt_iff₀ (exp_pos _)]
  linarith only [he,hl p hp t ht q hq hd']

end LeafDistance
end Flows.Anosov.Flow
