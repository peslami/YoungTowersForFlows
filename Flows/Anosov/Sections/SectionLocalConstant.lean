module

public import Flows.Anosov.Sections.SectionConstantSlice

/-! # Local constancy of the common limit -/

@[expose] public section
open Set MeasureTheory Filter Real Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Flow Transverse Metric
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    {F g : M → ℝ} {B : ℝ} {u : ℕ → ℝ}

/-- Constancy in a product chart.
The comparison of time integrals is uniform in the averaging length.
The full slice is chosen only after the two limits have been fixed. -/
theorem local_constant {p : M} (W : ProductChart A μ p)
    {α : ℝ} (ha : 0 < α) (hF : HolderControl F α B)
    (hg : Measurable g) (hu : Tendsto u atTop atTop) (ht : ∀ n, 0 < u n)
    (hlm : ∀ᵐ x ∂μ, Agrees A F g u x) :
    ∃ (E : Set M) (c : ℝ), IsOpen E ∧ p ∈ E ∧ ∀ᵐ x ∂μ.restrict E, g x = c := by
  obtain ⟨a,d,s,_,_,hs,he⟩ := W.adapted.1
  have hp := W.b.map_source W.source
  rw [he] at hp
  have hz : ((W.b p).1,(0:ℝ)) ∈ W.b.target := by
    rw [he]
    exact ⟨hp.1,neg_lt_zero.mpr hs,hs⟩
  obtain ⟨N⟩ := Heights.neighborhood W.adapted hz zero_lt_one
  let U := W.I ∩ ball (W.b p).1.1 N.ρ
  let V := W.J ∩ ball (W.b p).1.2 N.ρ
  let T := Ioo (-s) s
  let R := (U ×ˢ V) ×ˢ T
  have hu₀ : IsOpen U := W.firstOpen.inter isOpen_ball
  have hv : IsOpen V := W.secondOpen.inter isOpen_ball
  have hl : MapsTo Prod.fst R (ball (W.b p).1 N.ρ) := by
    intro z h
    rw [mem_ball,Prod.dist_eq]
    exact max_lt h.1.1.2 h.1.2.2
  have hd : R ⊆ W.b.target := by
    intro z h
    have hx := (N.control _ (hl h) _ (hl h) 0 (by simpa using N.height)).1
    rw [he] at hx ⊢
    exact ⟨hx.1,h.2⟩
  have : IsFiniteMeasure W.m := W.finite
  have : IsFiniteMeasure W.ν := W.first
  have : IsFiniteMeasure W.σ := W.second
  obtain ⟨K,hk,hK⟩ := variation hF ha W.adapted N hd hl
  have hm : MeasurableSet R := (hu₀.measurableSet.prod hv.measurableSet).prod measurableSet_Ioo
  have hdens := smaller_density W.density (show U ⊆ W.I from inter_subset_left)
    (show V ⊆ W.J from inter_subset_left)
  have hx := on_coordinates W.time hdens hu₀.measurableSet hv.measurableSet
    measurableSet_Ioo hd hlm
  have hy : ∀ᵐ z ∂((W.ν.restrict U).prod (W.σ.restrict V)).prod (volume.restrict T), z ∈ R := by
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact ae_restrict_mem hm
  obtain ⟨c,hc⟩ := constant_slice _ _ _ (f := g ∘ W.b.symm) (hy.and hx) (by
    intro x y h₁ h₂ hh
    exact Agrees.same hu ht hk (fun n => hK 1 ⟨one_pos,le_rfl⟩ _ (ht n).le _ (ht n).le)
      h₁.1 h₂.1 h₁.2 h₂.2 hh)
  refine ⟨W.b.symm '' R,c,W.b.isOpen_image_symm_of_subset_target
    ((hu₀.prod hv).prod isOpen_Ioo) hd,?_,?_⟩
  · exact ⟨W.b p,⟨⟨⟨W.labels.1,mem_ball_self N.radius⟩,
      ⟨W.labels.2,mem_ball_self N.radius⟩⟩,hp.2⟩,W.b.left_inv W.source⟩
  rw [← transport W.time hd hm]
  have he := (W.b.symm.continuousOn.mono hd).aemeasurable (μ := W.m.prod volume) hm
  apply (ae_map_iff he (measurableSet_eq_fun hg measurable_const)).mpr
  apply ae_iff.mpr
  refine le_zero_iff.mp (((compare hdens hu₀.measurableSet hv.measurableSet
    measurableSet_Ioo).2 _).trans ?_)
  rw [smul_apply,smul_eq_mul]
  exact le_of_eq (mul_eq_zero_of_right _ (ae_iff.mp hc))
