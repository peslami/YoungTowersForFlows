module

public import Flows.Anosov.Geometry.ChartNeighborhood

/-! # Uniform contraction and regularity on a finite atlas -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Flows.Anosov.Charts
/-- Uniform bound on a compact set.
Combine local bounds by taking the maximum on each finite union. -/
theorem uniform {X Y : Type} [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K)
    {l : Filter X} {P : ℝ → X → Y → Prop}
    (hm : ∀ ⦃C D⦄, C ≤ D → ∀ x y, P C x y → P D x y)
    (hp : ∀ y ∈ K, ∃ C : ℝ, ∀ᶠ z in l ×ˢ 𝓝 y, P C z.1 z.2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ x in l, ∀ y ∈ K, P C x y := by
  refine hK.induction_on (p := fun s => ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ x in l, ∀ y ∈ s, P C x y)
    ⟨1,le_rfl,by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨C,hC,h⟩
    exact ⟨C,hC,h.mono (fun x hx y hy => hx y (hst hy))⟩
  · rintro s t ⟨C,hC,h⟩ ⟨D,_,h'⟩
    refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
    filter_upwards [h,h'] with x hx hx' y hy
    exact hy.elim (fun hs => hm (le_max_left _ _) x y (hx y hs))
      (fun ht => hm (le_max_right _ _) x y (hx' y ht))
  · intro y hy
    obtain ⟨C,h⟩ := hp y hy
    obtain ⟨s,hs,t,ht,hst⟩ := Filter.mem_prod_iff.mp h
    refine ⟨t,mem_nhdsWithin_of_mem_nhds ht,max 1 C,le_max_left _ _,?_⟩
    filter_upwards [hs] with x hx z hz
    exact hm (le_max_right _ _) x z (hst (show (x,z) ∈ s ×ˢ t from ⟨hx,hz⟩))

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ι → Set E} {u : ι → E → ℝ} {C D r η : ℝ}
    {i j : ι} {x : E} {F : E × ℝ → ℝ} {B : E → E} {a c : ℝ}
    {V : Set E} {W : Set ℝ}

/-- Enlarging the uniform constant.
The two contraction factors stay fixed. -/
theorem Step.mono (h : Step U u C η i j V W B F a c) (hC : C ≤ D) :
    Step U u D η i j V W B F a c where
  openV := h.openV
  openW := h.openW
  a_pos := h.a_pos
  upper := h.upper.trans hC
  c_pos := h.c_pos
  small := h.small
  smaller := h.smaller
  source := h.source
  image := h.image
  update := h.update
  base_diff := h.base_diff
  diff := h.diff
  base := h.base
  line := h.line
  move := fun x hx y hy s hs => (h.move x hx y hy s hs).trans
    (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  bound := fun x hx s hs => (h.bound x hx s hs).trans hC
  contract := h.contract
  difference := by
    intro x hx y hy s hs t ht
    obtain ⟨h₁,h₂⟩ := h.difference x hx y hy s hs t ht
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _)),
      h₂.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩

/-- Local pair estimate.
The radius governs how far the second point may lie from the first. -/
def Patch (U : ι → Set E) (u : ι → E → ℝ) (η : ℝ) (i : ι)
    (C r : ℝ) (x : E) : Prop :=
  ‖u i x‖ ≤ C ∧ ∀ y, ‖x-y‖ ≤ r →
    ∃ j V W B F a c, x ∈ V ∧ y ∈ V ∧ Step U u C η i j V W B F a c

/-- Monotonicity of the pair estimate.
The same pair of charts works with a larger bound. -/
theorem Patch.mono (h : Patch U u η i C r x) (hl : C ≤ D) :
    Patch U u η i D r x := by
  refine ⟨h.1.trans hl,fun y hy => ?_⟩
  obtain ⟨j,V,W,B,F,a,c,hx,hy',hs⟩ := h.2 y hy
  exact ⟨j,V,W,B,F,a,c,hx,hy',hs.mono hl⟩

/-- Neighborhood of a closed patch point.
Vary the base point and radius together inside a ball on which one update applies. -/
theorem Data.patch (h : Data U u η i j x B F a c) :
    ∃ C, ∀ᶠ z in (𝓝 (0:ℝ)) ×ˢ 𝓝 x, Patch U u η i C z.1 z.2 := by
  obtain ⟨K,V,W,hx,hs⟩ := h.step
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp (hs.openV.mem_nhds hx)
  have hu : ContinuousAt (u i) x :=
    (h.action.continuousAt.comp (f := fun y => (B y,u j (B y))) (h.base.continuousAt.prodMk
      (h.continuous.comp h.base.continuousAt))).congr (h.update.mono (fun _ e => e.symm))
  have h₀ : ∀ᶠ y in 𝓝 x, ‖u i y‖ < ‖u i x‖ + 1 :=
    hu.norm.eventually (gt_mem_nhds (by linarith))
  have hd₂ : 0 < d/2 := by positivity
  refine ⟨max (‖u i x‖+1) K,?_⟩
  filter_upwards [prod_mem_prod (gt_mem_nhds hd₂)
    (inter_mem (Metric.ball_mem_nhds x hd₂) h₀)] with z hz
  refine ⟨hz.2.2.le.trans (le_max_left _ _),fun y hy =>
    ⟨j,V,W,B,F,a,c,hd' (Metric.ball_subset_ball (by linarith : d/2 ≤ d) hz.2.1),?_,
      hs.mono (le_max_right _ _)⟩⟩
  apply hd'
  rw [Metric.mem_ball]
  refine (dist_triangle y z.2 x).trans_lt ?_
  rw [dist_comm y,dist_eq_norm z.2 y]
  linarith [show z.1 < d/2 from hz.1,Metric.mem_ball.mp hz.2.1]

variable [Finite ι]

/-- Uniform estimates on a finite atlas.
Use compactness on the closure of each chart before choosing one common radius. -/
theorem finite_patches (hc : ∀ i, IsCompact (closure (U i)))
    (hd : ∀ i, ∀ x ∈ closure (U i), ∃ j B F a c, Data U u η i j x B F a c) :
    ∃ C R, 0 ≤ C ∧ 0 < R ∧ R ≤ 1 ∧ Cover U u C R η ∧
      ∀ i, ∀ x ∈ U i, ‖u i x‖ ≤ C := by
  have h (i : ι) : ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ closure (U i), Patch U u η i C r x := by
    refine uniform (hc i) (P := Patch U u η i) (fun _ _ h _ _ hp => hp.mono h) ?_
    intro x hx
    obtain ⟨j,B,F,a,c,h'⟩ := hd i x hx
    exact h'.patch
  choose C hC hp using h
  obtain ⟨D,hD⟩ := (Set.finite_range C).bddAbove
  have ht := eventually_all.mpr hp
  obtain ⟨R,hR,hR'⟩ := Metric.mem_nhds_iff.mp ht
  let r := min (R/2) 1
  have hr : 0 < r := by unfold r; positivity
  have hm : r ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr]
    exact (min_le_left _ _).trans_lt (half_lt_self hR)
  have h' (i : ι) (x) (hx : x ∈ U i) : Patch U u η i (max 0 D) r x :=
    (hR' hm i x (subset_closure hx)).mono
      ((hD (Set.mem_range_self i)).trans (le_max_right _ _))
  refine ⟨max 0 D,r,le_max_left _ _,hr,min_le_right _ _,?_,fun i x hx => (h' i x hx).1⟩
  exact fun i x hx y _ hy => (h' i x hx).2 y hy

/-- Regularity from pointwise data.
Local contraction at every closed chart point yields a common bound
for the derivatives and their Hölder seminorms. -/
theorem invariant [FiniteDimensional ℝ E] (ho : ∀ i, IsOpen (U i))
    (hc : ∀ i, IsCompact (closure (U i))) (hη : 0 < η) (hη' : η ≤ 1)
    (hd : ∀ i, ∀ x ∈ closure (U i), ∃ j B F a c, Data U u η i j x B F a c) :
    ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ ∀ i, ∀ x ∈ U i,
      (DifferentiableAt ℝ (u i) x ∧ ‖fderiv ℝ (u i) x‖ ≤ C) ∧
      ∀ y ∈ U i, ‖fderiv ℝ (u i) x-fderiv ℝ (u i) y‖ ≤ H * ‖x-y‖^η := by
  obtain ⟨C,R,hC,hr,hr',h,hb⟩ := finite_patches hc hd
  obtain ⟨H,hH,hh⟩ := h.regular ho hr hr' hC hη hη' hb
  exact ⟨2*C,H,by positivity,hH,hh⟩

end Flows.Anosov.Charts
