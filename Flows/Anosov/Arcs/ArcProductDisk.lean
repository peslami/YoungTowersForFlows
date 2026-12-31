module

public import Flows.Anosov.Arcs.ArcClosedProduct
public import Flows.Anosov.Arcs.ArcProduct
public import Flows.Anosov.Sections.SectionPointwiseDensity
public import Flows.Anosov.Visits.VisitsDiskMarginals

/-! # Transverse density for the closed arc rectangle -/

@[expose] public section
open Flows.Framework Set Metric Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Arcs
open Flow Transverse Visits Relative
variable {I J : Set ℝ} {α c C : ℝ} {H : ℝ × ℝ → ℝ}
    {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ}

/-- Product for a closed arc rectangle.
The marginals have mass one, while the transverse measure keeps
its original normalization. -/
structure ArcProduct (m : Measure (ℝ × ℝ)) (I J : Set ℝ) (H : ℝ × ℝ → ℝ) : Prop where
  masses :
    let ξ := firstMarginal m I J I
    let η := secondMarginal m I J J
    ξ univ = 1 ∧ ξ I = 1 ∧ η univ = 1 ∧ η J = 1
  regular : ∃ K c β : ℝ, 0 < c ∧ β ∈ Ioc (0 : ℝ) 1 ∧ HolderControl H β K ∧
    ∀ z ∈ I ×ˢ J, c ≤ H z
  density : ∃ a b, Density m (firstMarginal m I J I) (secondMarginal m I J J) I J H a b
  positive : 0 < m.real (I ×ˢ J)
  marginal :
    let ξ := firstMarginal m I J I
    let η := secondMarginal m I J J
    (∀ᵐ x ∂ξ, (∫ y, H (x,y) ∂η) = m.real (I ×ˢ J)) ∧
      (∀ᵐ y ∂η, (∫ x, H (x,y) ∂ξ) = m.real (I ×ˢ J))
  bounds :
    IntervalBounds (firstMarginal m I J I) I ∧ IntervalBounds (secondMarginal m I J J) J

/-- Removing the marginal normalization. -/
theorem read_marginal {p : ℝ} {f g : ℝ → ℝ} (hi : MeasurableSet I)
    (hν : ∀ᵐ x ∂ν, x ∈ I) (hp : 0 < p) (he : EqOn g f I)
    (h : (∫ x : I, f x / p ∂ν.comap Subtype.val) = 1) :
    (∫ x, g x ∂ν) = p := by
  rw [integral_subtype_comap hi (fun x => f x / p),Measure.restrict_eq_self_of_ae_mem hν,
    integral_div] at h
  exact (integral_congr_ae (hν.mono fun _ hx => he hx)).trans
    ((div_eq_iff hp.ne').mp h |>.trans (one_mul p))

/-- Changing the density outside the rectangle. -/
theorem prescribed_density {G : ℝ × ℝ → ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (h : Density m ν σ I J H c C) (hi : MeasurableSet I) (hj : MeasurableSet J)
    (he : EqOn G H (I ×ˢ J)) : Density m ν σ I J G c C := by
  refine ⟨h.lower,h.upper,fun z hz => by rw [he hz]; exact h.bounds z hz,
    h.integrable.congr ((ae_restrict_mem (hi.prod hj)).mono fun _ hz => (he hz).symm),?_⟩
  intro D hd Q hq hm hn
  exact (h.measure D hd Q hq hm hn).trans
    (setIntegral_congr_fun (hm.prod hn) fun _ hz => (he (prod_mono hd hq hz)).symm)

variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} [MeasurableSpace M] {μ : Measure M}

/-- Realization of the two label measures.
The density is extended only after its values on the closed product
have been fixed by normalizing the two projections. -/
theorem product (B : MeasuredBox μ U) (hw : Weight (labels U ×ˢ labels U) α B.H)
    (ha : 0 < α) (hi : IsCompact I) (hj : IsCompact J) (hoi : OrdConnected I)
    (hoj : OrdConnected J) (hi' : (interior I).Nonempty) (hj' : (interior J).Nonempty)
    (hu : I ⊆ labels U) (hv : J ⊆ labels U) :
    ∃ G, ArcProduct B.m I J G := by
  let := B.finite
  let := B.first
  let := B.second
  have hm := hi.measurableSet
  have hn := hj.measurableSet
  have hp : 0 < B.ν.real I := by
    obtain ⟨_,_,_,_,_,_,_,_,h⟩ := B.horizontal
    exact (h I I hoi hoi Subset.rfl hu hi').1
  have hq : 0 < B.σ.real J := by
    obtain ⟨_,_,_,_,_,_,_,_,h⟩ := B.vertical
    exact (h J J hoj hoj Subset.rfl hv hj').1
  obtain ⟨hx,hy,hx',hy',hξ,hη,hb⟩ := B.disk_marginals hu hv hm hn hp hq
  have g := smaller_density B.density hu hv
  have h₀ : Weight (I ×ˢ J) α B.H :=
    hw.pull ha (p := id) (prod_mono hu hv) (fun _ _ => le_rfl)
  obtain ⟨hp',_⟩ := g.marginals h₀ ha Subset.rfl Subset.rfl hm hn hm hn hp hq
  obtain ⟨h₁,h₂⟩ := g.pointwise h₀ ha hm hn hp hq
  obtain ⟨_,_,⟨a,_,K,hc,_,hk,hlo,hf⟩,u,v,hg⟩ :=
    g.normalize h₀ ha Subset.rfl Subset.rfl hm hn hm hn hp hq
  obtain ⟨G,L,hG,he⟩ := extend_labels hi hj hoi hoj
    (hi'.mono interior_subset) (hj'.mono interior_subset) ha hk hf
  refine ⟨G,⟨hx,hx',hy,hy'⟩,⟨L,a,min α 1,hc,⟨lt_min ha one_pos,min_le_right _ _⟩,hG,?_⟩,
    ⟨u,v,prescribed_density hg hm hn he⟩,hp',⟨?_,?_⟩,hb⟩
  · intro z hz
    rw [he hz]
    exact (hlo _ hz).1
  · filter_upwards [hξ] with x hxi
    exact read_marginal hn hη hp' (fun _ hz => he ⟨hxi,hz⟩) (h₁ ⟨x,hxi⟩)
  filter_upwards [hη] with y hyj
  exact read_marginal hm hξ hp' (fun _ hz => he ⟨hz,hyj⟩) (h₂ ⟨y,hyj⟩)

end Flows.Anosov.Arcs
