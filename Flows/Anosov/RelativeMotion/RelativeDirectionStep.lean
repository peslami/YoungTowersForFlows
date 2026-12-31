module

public import Flows.Anosov.RelativeMotion.RelativeDirectionBound

/-! # Contraction for nearby pairs of labels -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Charts
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {s : Finset (Box A)} {U V : Box A} {x y z e : ℝ × ℝ} {T B η α C D : ℝ}

/-- One comparison step.
Control the current difference by a local power term and a fraction of the next difference. -/
def DirectionStep (s : Finset (Box A)) (U : Box A) (e : ℝ × ℝ) (C α : ℝ)
    (x y : ℝ × ℝ) :=
  ∃ V ∈ s, ∃ u ∈ full V, ∃ v ∈ full V,
    ‖u-v‖^α ≤ 2*‖x-y‖^α ∧
    |A.pull U.b x e - A.pull U.b y e| ≤
      C * ‖x-y‖^α + (1/4)*|A.pull V.b u e - A.pull V.b v e|

/-- Larger comparison constant.
Keep the same terminal labels. -/
theorem DirectionStep.mono (h : DirectionStep s U e C α x y) (hle : C ≤ D) :
    DirectionStep s U e D α x y := by
  obtain ⟨V,hV,u,hu,v,hv,hd,h⟩ := h
  exact ⟨V,hV,u,hu,v,hv,hd,h.trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hle (by positivity)) _)⟩

/-- Local comparison for fixed time.
Extend strict contraction at the center to nearby pairs. -/
theorem flight_pairs (hz : z ∈ full U) (he : Direction e)
    (hq : A.act T (disk U.b z) ∈ V.core)
    (hc : ‖(fderiv ℝ (flight A U.b V.b T) (z,0) (e,0)).1‖ < 1/8)
    (hf : HolderDerivative η (flight A U.b V.b T) (z,0))
    (hB : 0 ≤ B) (hb : ∀ z ∈ full V, |A.pull V.b z e| ≤ B) :
    ∃ K L : ℝ, 0 < L ∧ ∀ᶠ p : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (z,z),
      ∃ u ∈ full V, ∃ v ∈ full V, ‖u-v‖ ≤ L * ‖p.1-p.2‖ ∧
        |A.pull U.b p.1 e - A.pull U.b p.2 e| ≤ K*‖p.1-p.2‖^η +
          (1/4)*|A.pull V.b u e - A.pull V.b v e| := by
  let F := flight A U.b V.b T
  let E := fun x : ℝ × ℝ => (x,(0:ℝ))
  have h₀ : (z,(0:ℝ)) ∈ U.b.target := U.outer (full_outer hz)
  have ht : ContinuousAt (A.act T ∘ U.b.symm) (z,0) :=
    (A.spatial T).continuous.continuousAt.comp (U.b.symm.continuousAt h₀)
  have hm : ContinuousAt (fun x => ‖(fderiv ℝ F x (e,0)).1‖) (z,0) :=
    ((hf.1.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).fst.norm
  have hp : ∀ᶠ x in 𝓝 z, E x ∈ domain A U.b V.b T ∧ (F (E x)).1 ∈ full V ∧
      ‖(fderiv ℝ F (E x) (e,0)).1‖ ≤ 1/4 := by
    have hh : ContinuousAt E z := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hh (U.b.open_target.mem_nhds h₀),hh (ht (V.open_core.mem_nhds hq)),
      hh (hm (ge_mem_nhds (hc.trans (by norm_num : (1:ℝ)/8 < 1/4))))] with w hw hu h
    exact ⟨⟨hw,hu.1⟩,full_of_core hu,h⟩
  obtain ⟨L,hL,hl⟩ := hf.pair
  obtain ⟨K,hK,hk⟩ := hf.2
  have hj : ContinuousAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (E p.1,E p.2)) (z,z) :=
    (continuousAt_fst.prodMk continuousAt_const).prodMk
      (continuousAt_snd.prodMk continuousAt_const)
  refine ⟨(B+1)*K,L+1,by positivity,?_⟩
  filter_upwards [continuousAt_fst.eventually hp,continuousAt_snd.eventually hp,
    hj.eventually hl,hj.eventually hk] with p hx hy hl hk
  have hn : ‖E p.1-E p.2‖ = ‖p.1-p.2‖ := by
    rw [Prod.norm_def]; simp [E]
  rw [hn] at hl hk
  refine ⟨_,hx.2.1,_,hy.2.1,(norm_fst_le _).trans (hl.trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))),?_⟩
  refine (compare_directions hx.1 hy.1 he hx.2.2 (hb _ hy.2.1)).trans ?_
  rw [mul_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hk (by positivity)) _

end Flows.Anosov.Relative
