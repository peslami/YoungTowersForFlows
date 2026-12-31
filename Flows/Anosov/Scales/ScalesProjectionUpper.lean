module

public import Flows.Anosov.Scales.ScalesNearCover
public import Flows.Anosov.Scales.ScalesUnstableJoin

/-! # Upper bounds for the projection derivative -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U W : Box A} {T r x y : ℝ} {p : ℝ × ℝ}
open Flow.Adapted
variable {C : ℝ} {f g : ℝ → ℝ}

/-- Real flight time.
Compare the horizontal derivative with intrinsic expansion. -/
theorem real_first_upper {a : M} (hC : 0 ≤ C) (ha : a ∈ U.b.source)
    (hb : A.act T a ∈ W.b.source)
    (h₀ : Compares A U.b C a) (h₁ : Compares A W.b C (A.act T a))
    (hf : DifferentiableAt ℝ f (U.b a).1.1) (hg : DifferentiableAt ℝ g (U.b a).1.2)
    (h : ∀ᶠ w in 𝓝 (U.b a), (flight A U.b W.b T w).1 = (f w.1.1,g w.1.2)) :
    |deriv f (U.b a).1.1| ≤ C^2 * A.un T a := by
  obtain ⟨_,v,_,hu,_,hv⟩ := A.unstable_line a
  obtain ⟨hn,hu'⟩ := hv _ hu
  have hm : v a ∈ A.unstable a := by rw [hu']; exact Submodule.mem_span_singleton_self _
  have he : (chartVector W.b (A.act T a) (A.push T a (v a))).1.1 =
      deriv f (U.b a).1.1 * (chartVector U.b a (v a)).1.1 :=
    congrArg Prod.fst (first_deriv U.adapted ha W.adapted hb hf hg h (v a))
  have hh := (h₁ (A.push T a (v a)) ((A.invariant T a (v a)).2.mp hm)).2
  rw [he,abs_mul,A.factor_spec A.unstable_line T a (v a) hm] at hh
  have hz := (U.adapted.unstable_slope ha hn hm).1
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hz)
  refine hh.trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h₀ _ hm).1 (A.factor_pos A.unstable_line _ _).le) hC).trans_eq ?_
  unfold un
  ring

/-- Projection derivative.
Apply the expansion bound on a bounded time interval. -/
theorem projected_upper (P : Parameters A) (H : ℝ) :
    ∃ K > 0, ∀ U ∈ P.s, ∀ W ∈ P.s, ∀ T : ℝ, T ≤ H →
      ∀ (p : ℝ × ℝ) (r : ℝ), Projects U W T p r →
      ∀ x ∈ ball p.1 r, (x,p.2) ∈ closedBall (0 : ℝ × ℝ) (2*U.r) →
      flight A U.b W.b T ((x,p.2),0) ∈ closedBall (0:Coordinates) (2*W.r) →
        |deriv (firstMap A U.b W.b T (p,0)) x| ≤ K := by
  obtain ⟨C,hC,h⟩ := arc_scale P.s P.nonempty
  obtain ⟨D,hD,hd⟩ := unstable_bounded A H
  have hc := zero_lt_one.trans_le hC
  refine ⟨C^2*D,by positivity,?_⟩
  intro U hu W hw T hT p r hj x hx ha hb
  have hy := mem_ball_self (x := p.2) (dist_nonneg.trans_lt (mem_ball.mp hx))
  have ht := at_zero (p := p) hx hy
  let a := disk U.b (x,p.2)
  have he : U.b a = ((x,p.2),0) := U.b.right_inv (hj ht).1
  have ha' : a ∈ U.outerBox := by
    refine ⟨U.b.map_target (hj ht).1,?_⟩
    change U.b a ∈ closedBall (0:Coordinates) (2*U.r)
    rw [he,mem_closedBall,Prod.dist_eq]
    exact max_le ha (by simp [U.pos.le])
  have hb' : A.act T a ∈ W.outerBox := ⟨(hj ht).2,hb⟩
  obtain ⟨hf,hg⟩ := hj.regular hx hy
  have hi := real_first_upper (U := U) (W := W) (f := firstMap A U.b W.b T (p,0))
    (g := secondMap A U.b W.b T (p,0)) hc.le ha'.1 hb'.1
    (h U hu a ha') (h W hw _ hb') (by rw [he]; exact hf.differentiableAt one_ne_zero)
    (by rw [he]; exact hg.differentiableAt one_ne_zero)
    (by rw [he]; filter_upwards [isOpen_ball.mem_nhds ht] with w hv using hj.read hv)
  rw [he] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (hd T hT _) (sq_nonneg _))

/-- Projected width.
Integrate the derivative estimate over the interval. -/
theorem projected_width (P : Parameters A) (H : ℝ) :
    ∃ K > 0, ∀ U ∈ P.s, ∀ W ∈ P.s, ∀ T : ℝ, T ≤ H →
      ∀ (p : ℝ × ℝ) (r : ℝ), Projects U W T p r →
      (∀ z ∈ ball ((p,(0:ℝ)):Coordinates) r,
        flight A U.b W.b T z ∈ closedBall (0:Coordinates) (2*W.r)) →
      p.2 ∈ closedBall (0:ℝ) (2*U.r) →
      ∀ x ∈ ball p.1 r, ∀ y ∈ ball p.1 r,
      x ∈ closedBall (0:ℝ) (2*U.r) → y ∈ closedBall (0:ℝ) (2*U.r) →
        |firstMap A U.b W.b T (p,0) y - firstMap A U.b W.b T (p,0) x| ≤ K * |y-x| := by
  obtain ⟨K,hK,h⟩ := projected_upper P H
  refine ⟨K,hK,?_⟩
  intro U hu W hw T ht p r hj ho hp x hx y hy hx' hy'
  have hr := mem_ball_self (x := p.2) (dist_nonneg.trans_lt (mem_ball.mp hx))
  have hs : Convex ℝ (ball p.1 r ∩ closedBall (0:ℝ) (2*U.r)) :=
    (convex_ball _ _).inter (convex_closedBall _ _)
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_deriv_le
    (s := ball p.1 r ∩ closedBall (0:ℝ) (2*U.r))
    (fun _ hv => (hj.regular hv.1 hr).1.differentiableAt one_ne_zero) ?_ hs ⟨hx,hx'⟩ ⟨hy,hy'⟩
  intro v hv
  rw [Real.norm_eq_abs]
  refine h U hu W hw T ht p r hj v hv.1 ?_ (ho _ (at_zero hv.1 hr))
  rw [mem_closedBall,Prod.dist_eq]
  exact max_le hv.2 hp

end Flows.Anosov.Scales
