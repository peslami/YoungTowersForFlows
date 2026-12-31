module

public import Flows.Anosov.Sections.SectionHorizontal
public import Flows.Anosov.Plante.PlanteSurfaceReturn

/-! # Box visits and unstable labels -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.Heights
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {p : M} {b : Chart M}

/-- The unstable label on the box. -/
def firstLabel (b : Chart M) (q : M) := (b q).1.1

set_option backward.isDefEq.respectTransparency false in
/-- Horizontal label comparison near the center. -/
theorem label_near (hb : A.Adapted b) (hp : p ∈ b.source) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : M × M in 𝓝 (p,p),
      dist (firstLabel b y.1) (firstLabel b y.2) ≤ C * dist y.1 y.2 := by
  let := A.smooth
  have hu : ∀ᶠ y in 𝓝 p, ContMDiffAt I₃ I₁ 1 (firstLabel b) y := by
    filter_upwards [b.open_source.mem_nhds hp] with y hy
    have h : ContMDiff 𝓘(ℝ,Coordinates) I₁ 1 (fun z : Coordinates => z.1.1) :=
      contMDiff_iff_contDiff.mpr (by fun_prop)
    exact (h _).comp y (hb.2.1.contMDiffAt (b.open_source.mem_nhds hy))
  let f := fun w : TangentBundle I₃ M => ‖mfderiv I₃ I₁ (firstLabel b) w.1 w.2‖
  have hc : ContinuousAt f ⟨p,0⟩ := by
    have h := hu.self_of_nhds.continuousAt_tangentMap (by decide) (x₀ := ⟨p,0⟩)
    simp only [f,norm_tangentSpace_vectorSpace]
    exact ((tangentBundleModelSpaceHomeomorph I₁).continuous.continuousAt.comp h).snd.norm
  obtain ⟨K,hK,h⟩ := scale A p f
    (by intro y; simp [f]) (by
      intro y s hs v
      simp only [f,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hs]) hc
  exact ⟨2*K,by positivity,near A hK.le hu h⟩

/-- Shift a hit to the left endpoint of the window.
The allowed window width and the label constant are fixed before
the expansion time is chosen. -/
theorem hit_near (hb : A.Adapted b) (hp : p ∈ b.source) {d : ℝ} (hd : 0 < d) :
    ∃ h C : ℝ, 0 < h ∧ 0 < C ∧ ∀ q : M, ∀ t s : ℝ, t ∈ Icc s (s+h) →
      ∀ r : ℝ, r ≤ h → A.act t q ∈ closedBall p r →
        dist (A.act s q) p < d ∧
        dist (firstLabel b (A.act s q)) (firstLabel b p) ≤ C * r := by
  obtain ⟨C,hC,hc⟩ := label_near hb hp
  have ht : ContinuousAt (fun z : M × ℝ => A.act z.2 z.1) (p,0) :=
    (A.joint.comp continuous_swap).continuousAt
  have hn : ∀ᶠ z : M × ℝ in 𝓝 (p,0), dist (A.act z.2 z.1) p < d :=
    ht (show ball p d ∈ 𝓝 (A.act 0 p) by rw [A.zero]; exact ball_mem_nhds _ hd)
  have hl : ∀ᶠ z : M × ℝ in 𝓝 (p,0),
      dist (firstLabel b z.1) (firstLabel b p) ≤ C * dist z.1 p :=
    ((continuousAt_fst (p := (p,(0:ℝ)))).tendsto.prodMk_nhds tendsto_const_nhds).eventually hc
  obtain ⟨h,hh,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (hn.and ((Plante.ClockAtlas.Integral.horizontal hb hp).and hl))
  refine ⟨h,C,hh,hC,?_⟩
  intro q t s hw r hr he
  have hz : (A.act t q,s-t) ∈ closedBall (p,(0:ℝ)) h := by
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,sub_zero]
    exact max_le ((mem_closedBall.mp he).trans hr)
      (abs_le.mpr ⟨by linarith [hw.2],by linarith [hw.1]⟩)
  obtain ⟨ha,hb',hl'⟩ := hs hz
  dsimp only at ha hb' hl'
  rw [A.add,sub_add_cancel] at ha hb'
  refine ⟨ha,?_⟩
  unfold firstLabel
  rw [hb']
  exact hl'.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp he) hC.le)

end Flows.Anosov.Flow.Heights
