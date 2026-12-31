module

public import Flows.Anosov.Conformal.AppendixShorten

/-! # Local comparison of the covering costs under a holonomy -/

@[expose] public section
open Set Filter MeasureTheory Real Function Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {φ : M → ℝ} {α K a R P r σ t : ℝ}

namespace LeafDistance
variable {D : LeafDistance A X a} {E : LeafDistance A Y a}
    {f : X → Y} {g : Y → X} {s : X → ℝ} {u : Y → ℝ} {W : Set X} {V : Set Y} {x : X}

/-- Uniform local cost. Choose the duration loss before
the threshold. Allow one third of the error for each of shortening,
truncating the weight integral and varying the center. -/
theorem TransportAt.local_cost (h : D.TransportAt E r f s W x)
    (hφ : HolderControl φ α K) (hα : 0 < α) (ha : 0 < a) (P : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ U ∈ 𝓝 x, ∀ T : ℝ, ∃ L : ℝ, ∀ p ∈ U, ∀ t ≥ L, T ≤ t-s p-δ ∧
      A.logCost φ P (t-s p-δ) (E.point (f p)) ≤
        D.density E φ P f s x + ε + A.logCost φ P t (D.point p) := by
  have h3 : 0 < ε/3 := by positivity
  have hc : Continuous (fun v : ℝ => (K+|P|)*v) := by fun_prop
  obtain ⟨δ,hd,hδ⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
    (hc.continuousWithinAt (x := 0)
      (gt_mem_nhds (show (K+|P|)*0 < ε/3 by simpa)))).exists
  have hd' : 0 < δ := hd
  change (K+|P|)*δ < ε/3 at hδ
  obtain ⟨U,hu,R,hR,_,hs,ht⟩ := h.tracking
  obtain ⟨L,hL⟩ := A.cost_tail hφ hα ha hR P h3
  have hv : ∀ᶠ p in 𝓝 x, D.density E φ P f s p < D.density E φ P f s x + ε/3 :=
    (h.continuous hφ hα ha P).eventually (gt_mem_nhds (lt_add_of_pos_right _ h3))
  have hb : ∀ᶠ p in 𝓝 x, s p < s x+1 :=
    (hs.continuousAt hu).eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨δ,hd',_,inter_mem hu (hv.and hb), fun T =>
    ⟨max L (T+δ) + (s x+1), ?_⟩⟩
  rintro p ⟨hp,hv',hb'⟩ t ht'
  have hl : max L (T+δ) ≤ t-s p := by linarith only [hb',ht']
  refine ⟨by linarith only [le_trans (le_max_right _ _) hl],?_⟩
  have h₁ := hL _ _ _ (ht p hp) t (le_trans (le_max_left _ _) hl)
  have h₂ := (abs_le.mp (A.logCost_change hφ hα (E.point (f p)) P (t-s p-δ) (t-s p))).2
  rw [show t-s p-δ-(t-s p) = -δ by ring, abs_neg, abs_of_pos hd'] at h₂
  unfold density at *
  linarith only [h₁,h₂,hδ,hv']

/-- Upper comparison in a neighborhood. The centers of
all long balls hitting a sufficiently small neighborhood belong to the
region of both cost and length control. -/
theorem TransportAt.local_image (h : D.TransportAt E r f s W x)
    (hφ : HolderControl φ α K) (hα : 0 < α) (ha : 0 < a) (hr : 0 < r) (P : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N ∈ 𝓝 x, ∀ Z ⊆ W ∩ N, (E.family φ P r).value (f '' Z) ≤
      ENNReal.ofReal (exp (D.density E φ P f s x + ε)) * (D.family φ P r).value Z := by
  obtain ⟨δ,hd,U,hu,hc⟩ := h.local_cost hφ hα ha P hε
  obtain ⟨V,hv,L,hl⟩ := h.shorten ha hr hd
  obtain ⟨ρ,hρ,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hu hv)
  have he : Tendsto (fun t : ℝ => exp (-a*t) * r) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))).mul_const r
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and
    (he.eventually (gt_mem_nhds (half_pos hρ))))
  refine ⟨Metric.ball x (ρ/2),Metric.ball_mem_nhds _ (half_pos hρ),fun Z hz => ?_⟩
  apply TimedCover.image_le
  intro T
  obtain ⟨M',hm⟩ := hc T
  refine ⟨max J (max L M'),?_⟩
  rintro ⟨p,t⟩ ht ⟨q,hq,hzq⟩
  change max J (max L M') ≤ t at ht
  obtain ⟨htJ,htL,htM⟩ := (and_congr_right_iff.mpr (fun _ => max_le_iff)).mp (max_le_iff.mp ht)
  obtain ⟨h0,hs⟩ := hJ t htJ
  have hq' := (D.radius h0 (show D.d t p q < r from hq)).trans hs
  have hq'' := Metric.mem_ball.mp (hz hzq).2
  obtain ⟨hp,hp'⟩ := hb (show p ∈ Metric.ball x ρ from
    Metric.mem_ball.mpr (by linarith only [dist_triangle p q x,hq',hq'']))
  obtain ⟨ht',hd'⟩ := hm p hp t htM
  refine ⟨(f p,t-s p-δ),ht',?_,hd'⟩
  rintro _ ⟨y,⟨hy,hy'⟩,rfl⟩
  exact hl p hp' t htL y (hz hy').1 hy

/-- Inverse logarithmic density. The two shifts cancel.
The cocycle is evaluated at the same initial and final point. -/
theorem TransportAt.inverse_density (h : D.TransportAt E r f s W x)
    (h' : E.TransportAt D r g u V (f x)) (hi : g (f x) = x) (hu : u (f x) = -s x)
    (hφ : HolderControl φ α K) (hα : 0 < α) (ha : 0 < a) (P : ℝ) :
    E.density D φ P g u (f x) = -D.density E φ P f s x := by
  obtain ⟨U,hU,R,hR,_,_,ht⟩ := h.tracking
  obtain ⟨U',hU',R',hR',_,_,ht'⟩ := h'.tracking
  have he := (ht x (mem_of_mem_nhds hU)).cocycle (ht' _ (mem_of_mem_nhds hU'))
    hφ hα ha hR hR' P
  have h0 := (A.omega_flow φ P (D.point x) 0).1
  simp [A.zero,Visits.total] at h0
  rw [hi,hu,add_neg_cancel,h0] at he
  unfold density
  rw [hi,hu]
  linarith only [he]

end LeafDistance
end Flows.Anosov.Flow
