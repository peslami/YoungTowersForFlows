module

public import Flows.Anosov.Sections.SectionFlightNear

/-! # First returns in the stable coordinate -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Adapted
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}

/-- First returns across the stable coordinate in Lemma 16.2.
The radius is fixed before the visits. The time error is at most ε
and the visits are separated by more than T, with T at least 2ε. -/
theorem stable_returns (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target)
    (hp : ∀ t, 0 < t → A.act t (disk b 0) ≠ disk b 0)
    {ε T : ℝ} (he : 0 < ε) (hT : 2*ε ≤ T) :
    ∃ a > 0, ∀ r : ℝ, 0 < r → r ≤ a →
      ∀ I J : Set ℝ, I ×ˢ J ⊆ Icc (-2*r) (2*r) ×ˢ Icc (-2*r) (2*r) →
      IsClosed J → Convex ℝ J →
      (∀ z ∈ I ×ˢ frontier J, ∀ s : ℝ, s < 0 →
        A.act s (disk b z) ∉ disk b '' (I ×ˢ J)) →
      ∀ x ∈ I, ∀ y ∈ J, ∀ u ∈ I, ∀ w ∈ J, ∀ t : ℝ,
      A.FirstPositive (disk b '' (I ×ˢ J)) (disk b (x,y)) t →
      A.act t (disk b (x,y)) = disk b (u,w) →
      ∃ τ Y, A.Continuation b J x y u w t ε τ Y ∧
        ∀ v ∈ J, Y v ∈ interior J ∧
          A.FirstPositive (disk b '' (I ×ˢ J)) (disk b (x,v)) (τ v) := by
  obtain ⟨a,ha,h⟩ := flight_near hb h₀ he
  obtain ⟨d,hd,hg⟩ := exclude_rectangles hb h₀ hp T
  have hm : ∀ᶠ v : ℝ × ℝ in 𝓝 0, (v,(0:ℝ)) ∈ b.target :=
    (show ContinuousAt (fun v : ℝ × ℝ => (v,(0:ℝ))) 0 by fun_prop)
      (b.open_target.mem_nhds h₀)
  obtain ⟨e,he',hf⟩ := Metric.mem_nhds_iff.mp hm
  refine ⟨min a (min d (e/4)),by positivity,?_⟩
  intro r hr hr' I J hR hj hc hs x hx y hy u hu w hw t ht hret
  simp only [le_min_iff] at hr'
  apply whole_stable hj hc.isPreconnected hx hy hu hw he.le hT
    (hg r hr hr'.2.1 _ hR) hs _ ht hret
  intro v hv z hz q hq s hs' hs''
  have hi {l k : ℝ} (hl : l ∈ I) (hk : k ∈ J) : (l,k) ∈ closedBall (0:ℝ × ℝ) (2*r) :=
    in_outer (hR (show (l,k) ∈ I ×ˢ J from ⟨hl,hk⟩)).1
      (hR (show (l,k) ∈ I ×ˢ J from ⟨hl,hk⟩)).2
  have hq' : ((z,q),(0:ℝ)) ∈ b.target :=
    hf (show (z,q) ∈ ball (0:ℝ × ℝ) e from mem_ball.mpr
      ((mem_closedBall.mp (hi hz hq)).trans_lt (by linarith [hr'.2.2])))
  have h₂ := h r hr hr'.1 (x,v) (hi hx hv) s (by linarith)
    (show A.act s (disk b (x,v)) ∈ diskSquare b r by
      rw [hs'']; exact mem_image_of_mem _ (hi hz hq))
  exact continuation_of_flight hb hc hv hq' hs''
    (fun k hk => ⟨(h₂ (x,k) (hi hx hk) rfl).1,(h₂ (x,k) (hi hx hk) rfl).2.1⟩)
    (fun k hk => (h₂ (x,k) (hi hx hk) rfl).2.2)

end Flows.Anosov.Flow
