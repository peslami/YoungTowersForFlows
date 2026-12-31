module

public import Flows.Anosov.Sections.SectionNested

/-! # Nonreturn near a nonperiodic point -/

@[expose] public section
open Set Metric
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
    {T : ℝ} {B S : Set M}

/-- No return near a nonperiodic point on a compact time interval.
The lower time bound must be strictly positive. The neighborhood
works simultaneously for the starting and ending points. -/
theorem no_return_compact {p : M} {h : ℝ} (hh : 0 < h)
    (hp : ∀ t, 0 < t → A.act t p ≠ p) (T : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ closedBall p r, ∀ t ∈ Icc h T, A.act t x ∉ closedBall p r := by
  let N := {z : ℝ × M × M | A.act z.1 z.2.1 ≠ z.2.2}
  have ho : IsOpen N := isOpen_ne_fun
    (A.joint.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    (continuous_snd.comp continuous_snd)
  have hs : Icc h T ×ˢ {(p,p)} ⊆ N := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    change y = (p,p) at hy
    subst y
    exact hp t (hh.trans_le ht.1)
  obtain ⟨U,V,_,hv,hu,hp',hi⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton ho hs
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (hp' (mem_singleton _)))
  rw [← closedBall_prod_same] at hr'
  refine ⟨r,hr,?_⟩
  intro x hx t ht hy
  exact (hi (show (t,x,A.act t x) ∈ U ×ˢ V from ⟨hu ht,hr' ⟨hx,hy⟩⟩)) rfl

/-- Short times for a transverse disk.
The disk supplies the initial time interval. Only the center needs
the nonperiodicity hypothesis. -/
theorem no_return_disk {p : M} {h : ℝ} (hh : 0 < h)
    (hp : ∀ t, 0 < t → A.act t p ≠ p) (T : ℝ)
    (hs : ∀ x ∈ S, ∀ t ∈ Ioc 0 h, A.act t x ∉ S) :
    ∃ r : ℝ, 0 < r ∧ ∀ R ⊆ S ∩ closedBall p r, ∀ x ∈ R, ∀ t ∈ Ioc 0 T, A.act t x ∉ R := by
  obtain ⟨r,hr,hc⟩ := A.no_return_compact hh hp T
  refine ⟨r,hr,?_⟩
  intro R hR x hx t ht hy
  rcases le_total t h with hth|hth
  · exact hs x (hR hx).1 t ⟨ht.1,hth⟩ (hR hy).1
  exact hc x (hR hx).2 t ⟨hth,ht.2⟩ (hR hy).2

end Flows.Anosov.Flow
