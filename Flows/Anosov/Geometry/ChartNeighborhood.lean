module

public import Flows.Anosov.Geometry.ChartInvariant
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # From pointwise bounds to a local graph transform -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Flows.Anosov.Charts
variable {ι E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : ι → Set E} {u : ι → E → ℝ} {C R K H η ε : ℝ}
    {i j : ι} {x y : E} {F : E × ℝ → ℝ} {B : E → E} {a c s : ℝ}
    {V : Set E} {W : Set ℝ}

/-- Local size and Lipschitz bound.
Use one constant on a common neighborhood. -/
theorem bounded_lipschitz {g : E → G} (hg : ContDiffAt ℝ 1 g x) :
    ∃ K : ℝ, ∃ V ∈ 𝓝 x, ∀ y ∈ V,
      ‖g y‖ ≤ K ∧ ∀ z ∈ V, ‖g y-g z‖ ≤ K * ‖y-z‖ := by
  obtain ⟨k,V,hV,h⟩ := hg.exists_lipschitzOnWith
  have h' : ∀ᶠ y in 𝓝 x, ‖g y‖ < ‖g x‖ + 1 :=
    hg.continuousAt.norm.eventually (gt_mem_nhds (by linarith))
  refine ⟨max (‖g x‖ + 1) k,_,inter_mem hV h',fun y hy =>
    ⟨hy.2.le.trans (le_max_left _ _),fun z hz => ?_⟩⟩
  exact (show ‖g y-g z‖ ≤ k * ‖y-z‖ by simpa only [dist_eq_norm] using
    (lipschitzOnWith_iff_dist_le_mul.mp h y hy.1 z hz.1)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Pointwise graph transform data.
Allow strict margins for the norms of both derivatives. -/
structure Data (U : ι → Set E) (u : ι → E → ℝ) (η : ℝ) (i j : ι)
    (x : E) (B : E → E) (F : E × ℝ → ℝ) (a c : ℝ) : Prop where
  base : ContDiffAt ℝ 2 B x
  action : ContDiffAt ℝ 2 F (B x,u j (B x))
  source : ∀ᶠ y in 𝓝 x, B y ∈ U j
  continuous : ContinuousAt (u j) (B x)
  update : ∀ᶠ y in 𝓝 x, u i y = F (B y,u j (B y))
  a_pos : 1 ≤ a
  slope : |deriv (fun s => F (B x,s)) (u j (B x))| < c
  inverse : ‖fderiv ℝ B x‖ < a
  small : c*a ≤ 1/4
  smaller : c*a*a^η ≤ 1/2

/-- Slope estimate near the graph.
Use continuity of the derivative in the slope variable. -/
theorem slope_near (hb : ContDiffAt ℝ 2 B x) (hf : ContDiffAt ℝ 2 F (B x,s))
    (hc : |deriv (fun r => F (B x,r)) s| < c) :
    ∀ᶠ z : E × ℝ in 𝓝 (x,s), DifferentiableAt ℝ F (B z.1,z.2) ∧
      |deriv (fun r => F (B z.1,r)) z.2| ≤ c := by
  have h₁ : ContinuousAt (fun z : E × ℝ => (B z.1,z.2)) (x,s) :=
    (hb.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
  have h₂ := hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)
  have h₃ := (h₂.continuousAt.clm_apply (continuousAt_const
    (y := ((0,1) : E × ℝ)))).abs
  rw [← fiber (hf.differentiableAt (by norm_num))] at hc
  filter_upwards [h₁.eventually (hf.eventually (by simp)),
    h₁.eventually (h₃.eventually (gt_mem_nhds hc))] with z hz hz'
  have hd := hz.differentiableAt (by norm_num)
  exact ⟨hd,by rw [← fiber hd]; exact le_of_lt hz'⟩

/-- Inverse estimate near the base point.
The strict norm bound persists on a neighborhood. -/
theorem base_near (hb : ContDiffAt ℝ 2 B x) (ha : ‖fderiv ℝ B x‖ < a) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ B y ∧ ‖fderiv ℝ B y‖ ≤ a := by
  have h' := hb.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)
  filter_upwards [hb.eventually (by simp),h'.continuousAt.norm.eventually
    (gt_mem_nhds ha)] with y hy hy'
  exact ⟨hy.differentiableAt (by norm_num),le_of_lt hy'⟩

/-- Common neighborhood for the coefficients.
Control both affine coefficients and the action in the base variable. -/
theorem smooth_near (hb : ContDiffAt ℝ 2 B x) (hf : ContDiffAt ℝ 2 F (B x,s)) :
    ∃ K : ℝ, ∃ S ∈ 𝓝 (x,s), ∀ z ∈ S,
      ‖term F B z‖ ≤ K ∧ ∀ w ∈ S,
      ‖F (B z.1,z.2)-F (B w.1,w.2)‖ ≤ K * ‖z-w‖ ∧
      ‖term F B z-term F B w‖ ≤ K * ‖z-w‖ ∧
      ‖multiplier F B z-multiplier F B w‖ ≤ K * ‖z-w‖ := by
  have hf' : ContDiffAt ℝ 1 (fun z : E × ℝ => F (B z.1,z.2)) (x,s) :=
    (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp (x,s)
      (f := fun z : E × ℝ => (B z.1,z.2))
      (((hb.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp _ contDiffAt_fst).prodMk
        contDiffAt_snd)
  obtain ⟨h₁,h₂⟩ := coefficients hb hf
  obtain ⟨L,P,hP,hp⟩ := bounded_lipschitz hf'
  obtain ⟨M,Q,hQ,hq⟩ := bounded_lipschitz h₁
  obtain ⟨N,T,hT,ht⟩ := bounded_lipschitz h₂
  refine ⟨max L (max M N),_,inter_mem hP (inter_mem hQ hT),fun z hz =>
    ⟨(hq z hz.2.1).1.trans ((le_max_left _ _).trans (le_max_right _ _)),fun w hw => ?_⟩⟩
  exact ⟨((hp _ hz.1).2 _ hw.1).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (norm_nonneg _)),((hq _ hz.2.1).2 _ hw.2.1).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
        (le_max_right _ _)) (norm_nonneg _)),(multiplier_sub z w).trans
      (((ht _ hz.2.2).2 _ hw.2.2).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)))⟩

/-- Local graph transform from pointwise estimates.
Choose a product of balls where the derivative bounds hold and
apply the mean value inequality along each coordinate. -/
theorem Data.step (h : Data U u η i j x B F a c) :
    ∃ K V W, x ∈ V ∧ Step U u K η i j V W B F a c := by
  obtain ⟨L,S,hS,hL⟩ := smooth_near h.base h.action
  obtain ⟨V,hV,T,hT,hs⟩ := mem_nhds_prod_iff.mp
    (inter_mem hS (slope_near h.base h.action h.slope))
  obtain ⟨r,hr,hW⟩ := Metric.mem_nhds_iff.mp hT
  let W := Metric.ball (u j (B x)) r
  have hw : ∀ᶠ y in 𝓝 x, u j (B y) ∈ W :=
    (h.continuous.comp h.base.continuousAt).eventually (Metric.ball_mem_nhds _ hr)
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp (inter_mem hV
    (inter_mem (base_near h.base h.inverse) (inter_mem h.source (inter_mem h.update hw))))
  let P := Metric.ball x d
  have hg {y : E} (hy : y ∈ P) {s : ℝ} (hp : s ∈ W) : (y,s) ∈ S ∧
      DifferentiableAt ℝ F (B y,s) ∧ |deriv (fun r => F (B y,r)) s| ≤ c :=
    hs ⟨(hd' hy).1,hW hp⟩
  have h₀ {y : E} (hy : y ∈ P) : DifferentiableAt ℝ B y ∧ ‖fderiv ℝ B y‖ ≤ a :=
    (hd' hy).2.1
  have hc := (abs_nonneg _).trans h.slope.le
  refine ⟨max a L,P,W,Metric.mem_ball_self hd,Metric.isOpen_ball,Metric.isOpen_ball,
    h.a_pos,le_max_left _ _,hc,h.small,h.smaller,fun _ hy => (hd' hy).2.2.1,
    fun _ hy => (hd' hy).2.2.2.2,fun _ hy => (hd' hy).2.2.2.1,fun _ hy => (h₀ hy).1,
    fun _ hy _ hp => (hg hy hp).2.1,?_,?_,?_,
    fun _ hy _ hp => (hL _ (hg hy hp).1).1.trans (le_max_right _ _),?_,?_⟩
  · intro y hy z hz
    exact (convex_ball x d).norm_image_sub_le_of_norm_fderiv_le
      (fun _ h' => (h₀ h').1) (fun _ h' => (h₀ h').2) hz hy
  · intro y hy s hs t ht
    refine (convex_ball (u j (B x)) r).norm_image_sub_le_of_norm_deriv_le
      (f := fun r => F (B y,r)) (fun r hr => ?_) (fun r hr => ?_) ht hs
    · exact ((hg hy hr).2.1.hasFDerivAt.comp r
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (B y) r)).differentiableAt
    · rw [Real.norm_eq_abs]
      exact (hg hy hr).2.2
  · intro y hy z hz s hs
    have hm := ((hL _ (hg hy hs).1).2 _ (hg hz hs).1).1
    simpa [Prod.norm_def] using hm.trans (mul_le_mul_of_nonneg_right
      (le_max_right a L) (norm_nonneg _))
  · intro y hy s hs
    exact (multiplier_bound (B := B) (x := y) (hg hy hs).2.1).trans
      (mul_le_mul (hg hy hs).2.2 (h₀ hy).2 (norm_nonneg _) hc)
  · intro y hy z hz s hs t ht
    have hm := ((hL _ (hg hy hs).1).2 _ (hg hz ht).1).2
    exact ⟨hm.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
      hm.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

end Flows.Anosov.Charts
