module

public import Flows.Anosov.Plante.PlanteThin

/-! # Support of transverse mass -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {a : Axis} {x y z : G.level 0}
section
open Cover
variable {B : G.Cover} {Q R : G.Square}

/-- Support.
Require strictly positive mass on all neighborhoods in all applicable squares. -/
def Cover.InSupport (B : G.Cover) (a : Axis) := B.LocalMass a (fun m => 0 < m)

/-- Monotonicity of positivity.
A lower bound by a positive number implies positivity. -/
theorem Cover.positive_mono : Monotone (fun m : ℝ => 0 < m) :=
  fun _ _ h => fun hs => hs.trans_le h

/-- Finite null unions.
Use finite subadditivity and nonnegativity. -/
theorem Cover.null_family (B : G.Cover) (a : Axis) (Q : G.Square)
    {κ : Type} (U : κ → Set (G.level 0))
    (hu : ∀ i, B.mass Q a (U i) = 0) (s : Finset κ) :
    B.mass Q a (⋃ i ∈ s, U i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] using B.empty Q a
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    refine le_antisymm ((B.subadditive Q a).trans ?_) (B.nonneg Q a _)
    rw [hu,ih,add_zero]

/-- Vanishing off the support.
Negate the local positivity test in a single square. -/
theorem Cover.zero_away (B : G.Cover) (a : Axis) (Q : G.Square) (hx : x ∈ Q.region)
    (hn : ¬ B.InSupport a x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ B.mass Q a U = 0 := by
  have h : ¬ ∀ U ∈ 𝓝 x, 0 < B.mass Q a U :=
    fun h => hn (local_of_square positive_mono hx h)
  push Not at h
  obtain ⟨U,hu,he⟩ := h
  obtain ⟨V,hv,ho,hx'⟩ := _root_.mem_nhds_iff.mp hu
  exact ⟨V,ho,hx',le_antisymm ((B.monotone Q a hv).trans he) (B.nonneg Q a V)⟩

/-- Existence of a support point.
Compactness and normalization exclude a cover by null neighborhoods. -/
theorem Cover.supported (B : G.Cover) (a : Axis) : ∃ x, B.InSupport a x := by
  by_contra! h
  have hz (Q : G.Square) : B.mass Q a univ = 0 := by
    choose U ho hx hu using fun x : Q.region => B.zero_away a Q x.property (h x)
    obtain ⟨s,hs⟩ := Q.compact.elim_finite_subcover U ho
      (fun x he => mem_iUnion.mpr ⟨⟨x,he⟩,hx ⟨x,he⟩⟩)
    refine le_antisymm (le_trans ?_ (B.null_family a Q U hu s).le) (B.nonneg Q a _)
    apply B.projection
    exact image_mono fun _ hm => ⟨hm.1,hs hm.1⟩
  have he := B.unit a
  simp [hz] at he

/-- Propagation along a plaque.
Apply the local bound with the positivity condition. -/
theorem Cover.InSupport.along (h : B.InSupport a x)
    (hx : x ∈ Q.core) (hy : y ∈ Q.core) (he : Q.coord a x = Q.coord a y) :
    B.InSupport a y := LocalMass.same h positive_mono hx hy he

/-- Pullback of support.
Apply the transport estimate on a neighborhood with comparable labels. -/
theorem Cover.InSupport.pull {k : ℕ} (h : B.InSupport a (G.moveInt (a.step k) x)) :
    B.InSupport a x := by
  obtain ⟨R,hR⟩ := Square.nearby (G.moveInt (a.step k) x)
  intro Q hQ U hu
  obtain ⟨V,hV,hh⟩ := Q.d.local_pairs R.d a (a.step k) hQ.1 hR.1
  let W := V ∩ Q.core ∩ U
  have hw : W ∈ 𝓝 x := inter_mem (inter_mem hV (Q.opened.mem_nhds hQ)) hu
  have he : G.moveInt (a.step k) '' W ∈ 𝓝 (G.moveInt (a.step k) x) := by
    have ht : Tendsto (G.moveInt (-(a.step k))) (𝓝 (G.moveInt (a.step k) x)) (𝓝 x) := by
      simpa only [moveInt_add,neg_add_cancel,moveInt_zero] using
        (G.moveInt_continuous (-(a.step k))).tendsto (G.moveInt (a.step k) x)
    filter_upwards [ht hw] with y hy
    exact ⟨_,hy,by rw [moveInt_add,add_neg_cancel,moveInt_zero]⟩
  have hp := (h R hR _ he).trans_le
    (B.transport Q R a k (U := W) (fun _ h => Q.core_sub h.1.2)
      (fun _ h₁ _ h₂ => hh _ h₁.1.1 _ h₂.1.1))
  exact (pos_of_mul_pos_right hp (Nat.cast_nonneg _)).trans_le (B.monotone Q a inter_subset_right)

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
